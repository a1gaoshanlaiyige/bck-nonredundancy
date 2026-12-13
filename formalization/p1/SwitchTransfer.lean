import Counts

/-!
# Transferring P₁ upper bounds to its switched predicate R₁

We give an exact finite reduction for *arbitrary* lists, including tuples
with repeated variables. The additive loss in the final bound is n(n+1)/2.
The only rank argument is a direct elimination proof over Bool with XOR.
No upper estimate for unrestricted relative P₁ is assumed in the main
statement: it extracts a relative list from the given switched one.
-/

namespace P1.Transfer

variable {I A : Type}

/-- Linear functionals on bit vectors, in additive notation only. -/
private def Linear (f : (A → Bool) → Bool) :=
  ∀ x y : A → Bool, f (fun a => x a ^^ y a) = (f x ^^ f y)

private theorem zero_of_linear {f : (A → Bool) → Bool} (h : Linear f) :
    f (fun _ => false) = false := by
  simpa only [Bool.xor_self] using h (fun _ => false) (fun _ => false)

/-- Eliminate a coordinate. If a pivot is used, functionals isolating
    the other rows vanish on the pivot and survive elimination unchanged. -/
private theorem independent [DecidableEq I] (coords : List A) (rows : List I)
    (hrows : rows.Nodup) (v : I → A → Bool)
    (hs : ∀ i ∈ rows, ∀ a, a ∉ coords → v i a = false)
    (dual : ∀ i ∈ rows, ∃ f, Linear f ∧ ∀ j ∈ rows, f (v j) = decide (i=j)) :
    rows.length ≤ coords.length := by
  induction coords generalizing rows v with
  | nil =>
    cases rows with
    | nil => exact Nat.le_refl _
    | cons i is =>
      obtain ⟨f,hf,h⟩ := dual i (by simp)
      have hz : v i = fun _ => false := by funext a; exact hs i (by simp) a (by simp)
      have hi := h i (by simp)
      simp [hz,zero_of_linear hf] at hi
  | cons a rest ih =>
    by_cases hp : ∃ p ∈ rows, v p a = true
    · obtain ⟨p,hp,h⟩ := hp
      let r := rows.erase p
      let w := fun i => if v i a then (fun b => v i b ^^ v p b) else v i
      have hsub : ∀ j ∈ r, j ∈ rows := fun _ hj => List.mem_of_mem_erase hj
      have hs' : ∀ j ∈ r, ∀ b, b ∉ rest → w j b = false := by
        intro j hj b hb
        by_cases he : b = a
        · subst b
          cases hv : v j a <;> simp [w,hv,h]
        · have hn : b ∉ a::rest := by simp [he,hb]
          unfold w
          split <;> simp [hs j (hsub j hj) b hn,hs p hp b hn]
      have dual' : ∀ i ∈ r, ∃ f, Linear f ∧ ∀ j ∈ r, f (w j) = decide (i=j) := by
        intro i hi
        obtain ⟨f,hf,hv⟩ := dual i (hsub _ hi)
        have hn : i ≠ p := by
          intro e
          exact hrows.not_mem_erase (e ▸ hi)
        refine ⟨f,hf,?_⟩
        intro j hj
        unfold w
        split
        · rw [hf,hv j (hsub _ hj), hv p hp]
          simp [hn]
        · exact hv j (hsub _ hj)
      have hl := ih r (hrows.erase p) w hs' dual'
      unfold r at hl
      rw [List.length_erase_of_mem hp] at hl
      rw [List.length_cons]
      omega
    · have hs' : ∀ j ∈ rows, ∀ b, b ∉ rest → v j b = false := by
        intro j hj b hb
        by_cases he : b=a
        · subst b
          exact (Bool.not_eq_true _).mp (fun h => hp ⟨j,hj,h⟩)
        · exact hs j hj b (by simp [he,hb])
      exact Nat.le_trans (ih rows hrows v hs' dual) (Nat.le_succ _)

private theorem fin_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hlt he
  rw [List.getElem_finRange, List.getElem_finRange] at he
  have e : i = j := congrArg Fin.val he
  omega

private theorem get_inj {l : List I} (hn : l.Nodup) {i j : Fin l.length}
    (e : l.get i = l.get j) : i = j := by
  apply Fin.ext
  apply List.getElem?_inj i.isLt hn
  rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem j.isLt]
  exact congrArg some e

/-! ## Square-free feature vectors -/

private def triangle : (n : Nat) → List (Fin n × Fin n)
  | 0 => []
  | n+1 => ((List.finRange (n+1)).map fun j => (0,j)) ++
      ((triangle n).map fun p => (p.1.succ,p.2.succ))

private theorem length_triangle (n : Nat) : 2*(triangle n).length = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangle, List.length_append, List.length_map, List.length_map,
      List.length_finRange, Nat.mul_add, ih, Nat.mul_succ (n+1), Nat.succ_mul n]
    omega

private theorem mem_triangle {n : Nat} (i j : Fin n) (hle : i ≤ j) :
    (i,j) ∈ triangle n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [triangle, List.mem_append]
    induction i using Fin.cases with
    | zero => exact Or.inl (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
    | succ a =>
      induction j using Fin.cases with
      | zero => change a.val+1 ≤ 0 at hle; omega
      | succ b =>
        change a.val+1 ≤ b.val+1 at hle
        exact Or.inr (List.mem_map.mpr ⟨(a,b),ih a b (by omega),rfl⟩)

private abbrev Feature (n : Nat) := Option (Fin n × Fin n)

private def coords (n : Nat) : List (Feature n) := none :: (triangle n).map some

private theorem length_coords (n : Nat) :
    2*(coords n).length = n*(n+1)+2 := by
  rw [coords,List.length_cons,List.length_map,Nat.mul_succ,length_triangle]

variable {n t : Nat}

private def vector (σ : Fin n → Bool) : Feature n → Bool
  | none => true
  | some (i,j) => if i ≤ j then σ i && σ j else false

private theorem outside (σ : Fin n → Bool) (a : Feature n)
    (ha : a ∉ coords n) : vector σ a = false := by
  rcases a with _ | ⟨i,j⟩
  · simp [coords] at ha
  · have he : ¬ i ≤ j := fun h => ha (List.mem_cons_of_mem _ <|
      List.mem_map.mpr ⟨(i,j), mem_triangle i j h, rfl⟩)
    simp [vector,he]

private def pair (a b : Fin n) : Feature n := if a ≤ b then some (a,b) else some (b,a)

private theorem product (σ : Fin n → Bool) (a b : Fin n) :
    vector σ (pair a b) = (σ a && σ b) := by
  by_cases h : a ≤ b
  · simp [pair,vector,h]
  · simp [pair,vector,h,show b ≤ a by omega,Bool.and_comm]

private def oddFail (a b c : Fin n) (v : Feature n → Bool) : Bool :=
  v none ^^ v (pair a a) ^^ v (pair b b) ^^ v (pair c c)

private def clash (a b : Fin n) (v : Feature n → Bool) : Bool := v (pair a b)

private theorem odd_linear (a b c : Fin n) : Linear (oddFail a b c) := by
  intro x y
  simp only [oddFail]
  have h : ∀ i j k l : Bool, ((i ^^ j) ^^ (k ^^ l)) = ((i ^^ k) ^^ (j ^^ l)) :=
    by decide
  rw [h (x none), h (x none ^^ _), h (x none ^^ _ ^^ _)]

private theorem clash_linear (a b : Fin n) : Linear (clash a b) := by
  intro x y
  rfl

/-- Four parity checks and five collision checks suffice. They allow
    exactly six bit patterns, independently of variable repetitions. -/
private def tests (w : Eight (Fin n)) : List ((Feature n → Bool) → Bool) :=
  let (x,a,s,b,y,u,r,v) := w
  [oddFail x a s, oddFail b y u, oddFail x b r, oddFail a y v,
   clash x a, clash b y, clash x b, clash a y, clash s u]

private theorem tests_linear (w : Eight (Fin n)) {f : (Feature n → Bool) → Bool}
    (hf : f ∈ tests w) : Linear f := by
  rcases w with ⟨x,a,s,b,y,u,r,v⟩
  simp only [tests,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact odd_linear _ _ _ | exact clash_linear _ _

set_option synthInstance.maxSize 1024 in
local instance wordDec : DecidableEq Word := inferInstance

private theorem table : ∀ x a s b y u r v : Bool,
    Q (x,a,s,b,y,u,r,v) ↔
      ((true ^^ x ^^ a ^^ s) = false ∧ (true ^^ b ^^ y ^^ u) = false ∧
       (true ^^ x ^^ b ^^ r) = false ∧ (true ^^ a ^^ y ^^ v) = false ∧
       (x && a) = false ∧ (b && y) = false ∧ (x && b) = false ∧
       (a && y) = false ∧ (s && u) = false) := by decide

private theorem tests_iff (w : Eight (Fin n)) (σ : Fin n → Bool) :
    Q (evaluate σ w) ↔ ∀ f ∈ tests w, f (vector σ) = false := by
  rcases w with ⟨x,a,s,b,y,u,r,v⟩
  simp only [tests,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true, evaluate,
    oddFail,clash,product,Bool.and_self]
  exact table _ _ _ _ _ _ _ _

/-! ## Split the clauses by their private test -/

private theorem failed_test {w : Eight (Fin n)} {σ : Fin n → Bool}
    (h : ¬Q (evaluate σ w)) :
    ∃ f, f ∈ tests w ∧ f (vector σ) = true := by
  apply Classical.byContradiction
  intro hn
  apply h
  apply (tests_iff _ _).mpr
  intro f hf
  exact (Bool.not_eq_true _).mp (fun he => hn ⟨f,hf,he⟩)

/-- This part does not use switch variables. Each chosen test fails
    its own Q constraint and no other Q constraint. -/
private theorem bad_count (l : List (Fin t)) (hl : l.Nodup)
    (w : Fin t → Eight (Fin n)) (σ : Fin t → Fin n → Bool)
    (bad : ∀ i ∈ l, ¬Q (evaluate (σ i) (w i)))
    (pass : ∀ i j, i ≠ j → Q (evaluate (σ j) (w i))) :
    2*l.length ≤ n*(n+1)+2 := by
  rw [←length_coords]
  apply Nat.mul_le_mul_left
  apply independent (coords n) l hl (fun i => vector (σ i)) (fun _ _ => outside _)
  intro i hi
  obtain ⟨f,hf,he⟩ := failed_test (bad i hi)
  refine ⟨f,tests_linear (w i) hf,?_⟩
  intro j _
  by_cases h : i=j
  · subst j; simpa using he
  · have hz := (tests_iff _ _).mp (pass i j h) f hf
    simpa [h] using hz

private theorem split_length {U : Type} (p : U → Bool) (l : List U) :
    (l.filter p).length + (l.filter fun x => !(p x)).length = l.length := by
  simpa using (List.filter_append_perm p l).length_eq

private theorem empty (n : Nat) : Relative n 0 :=
  ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

private theorem group (l : List (Fin t)) (hl : l.Nodup) (w : Fin t → Eight (Fin n))
    (σ : Fin t → Fin n → Bool) (s : Fin t → Fin n)
    (hσ : ∀ j i, R (evaluate (σ j) (w i)) (σ j (s i)) ↔ i ≠ j)
    (good : ∀ i ∈ l, Q (evaluate (σ i) (w i)))
    (b : Fin n) (hs : ∀ i ∈ l, s i = b) : Relative n l.length := by
  refine ⟨fun i => w (l.get i), ?_⟩
  intro j
  have hj := l.get_mem j
  have hbad : ¬R (evaluate (σ (l.get j)) (w (l.get j))) (σ (l.get j) (s (l.get j))) :=
    fun e => (hσ _ _).mp e rfl
  have off : σ (l.get j) (s (l.get j)) = false :=
    (Bool.not_eq_true _).mp (fun e => hbad (.inr ⟨good _ hj,e⟩))
  refine ⟨σ (l.get j), ?_⟩
  intro i
  constructor
  · rintro rfl
    exact (good _ hj).resolve_right (fun p => hbad (.inl ⟨p,off⟩))
  · intro ne
    have he := (hσ (l.get j) (l.get i)).mpr (fun e => ne (get_inj hl e))
    have hb : s (l.get i) = s (l.get j) := (hs _ (l.get_mem i)).trans (hs _ hj).symm
    rw [hb,off] at he
    exact he.elim And.left (fun h => Bool.false_ne_true h.2 |>.elim)

private theorem groups (w : Fin t → Eight (Fin n))
    (σ : Fin t → Fin n → Bool) (s : Fin t → Fin n)
    (hσ : ∀ j i, R (evaluate (σ j) (w i)) (σ j (s i)) ↔ i ≠ j)
    (b : List (Fin n)) (l : List (Fin t)) (hl : l.Nodup)
    (good : ∀ i ∈ l, Q (evaluate (σ i) (w i)))
    (hs : ∀ i ∈ l, s i ∈ b) : ∃ k, Relative n k ∧ l.length ≤ b.length*k := by
  induction b generalizing l with
  | nil =>
    cases l with
    | nil => exact ⟨0, empty n, Nat.le_refl _⟩
    | cons a l => have hh := hs a (by simp); simp at hh
  | cons x b ih =>
    let p := fun i => decide (s i=x)
    let a := l.filter p
    let r := l.filter fun i => !(p i)
    have hg : Relative n a.length := by
      apply group a (hl.sublist List.filter_sublist) w σ s hσ
        (fun _ h => good _ (List.mem_filter.mp h).1) x
      intro i hi
      exact of_decide_eq_true (List.mem_filter.mp hi).2
    have hr : ∀ i ∈ r, s i ∈ b := by
      intro i hi
      obtain ⟨hm,hn⟩ := List.mem_filter.mp hi
      have ne : s i ≠ x := by simpa [p] using hn
      exact (List.mem_cons.mp (hs _ hm)).resolve_left ne
    obtain ⟨k,hk,he⟩ := ih r (hl.sublist List.filter_sublist)
      (fun _ h => good _ (List.mem_filter.mp h).1) hr
    have hv : a.length + r.length = l.length := split_length p l
    rw [List.length_cons]
    rcases Nat.le_total a.length k with h | h
    · refine ⟨k,hk,?_⟩
      rw [Nat.succ_mul]
      omega
    · refine ⟨a.length,hg,?_⟩
      have hh := Nat.mul_le_mul_left b.length h
      rw [Nat.succ_mul]
      omega

/-- One good test lets us subtract its vector from all the bad ones,
    removing the constant coordinate from the dimension bound. -/
private theorem bad_with_anchor (l : List (Fin t)) (hl : l.Nodup)
    (w : Fin t → Eight (Fin n)) (σ : Fin t → Fin n → Bool)
    (bad : ∀ i ∈ l, ¬Q (evaluate (σ i) (w i)))
    (pass : ∀ i j, i ≠ j → Q (evaluate (σ j) (w i)))
    (p : Fin t) (hp : Q (evaluate (σ p) (w p))) :
    2*l.length ≤ n*(n+1) := by
  let v := fun i a => vector (σ i) a ^^ vector (σ p) a
  let r := (triangle n).map some
  have hs : ∀ i ∈ l, ∀ a, a ∉ r → v i a = false := by
    intro i _ a ha
    cases a with
    | none => exact Bool.xor_self _
    | some z =>
      have he : some z ∉ coords n := by simp only [coords,List.mem_cons]; grind
      simp only [v, outside _ _ he,Bool.xor_self]
  rw [←length_triangle, ←show r.length = (triangle n).length from List.length_map some]
  apply Nat.mul_le_mul_left
  apply independent r l hl v hs
  intro i hi
  obtain ⟨f,hf,he⟩ := failed_test (bad i hi)
  have hn : i ≠ p := fun e => bad i hi (e.symm ▸ hp)
  have hz := (tests_iff _ _).mp (pass i p hn) f hf
  have hlin := tests_linear (w i) hf
  refine ⟨f,hlin,?_⟩
  intro j _
  unfold v
  rw [hlin,hz,Bool.xor_false]
  by_cases h : i=j
  · subst j; simpa using he
  · simpa [h] using (tests_iff _ _).mp (pass i j h) f hf

private theorem single (h : 2 ≤ n) : Relative n 1 := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  refine ⟨fun _ => (a,b,b,b,a,b,b,b), ?_⟩
  intro i
  refine ⟨fun k => decide (k.val=0),?_⟩
  intro j
  have he : j=i := Fin.ext (by omega)
  exact ⟨fun _ => rfl, fun ne => (ne he).elim⟩

private theorem tiny (h : n ≤ 1) (hw : Switched n t) :
    2*t ≤ n*(n+1) := by
  obtain ⟨w,hσ⟩ := hw
  by_cases ht : 0<t
  · let i : Fin t := ⟨0,ht⟩
    have hn : n=1 := by have := (w i).2.isLt; omega
    have e : ∀ u v : Fin n, u=v := by
      intro u v
      apply Fin.ext
      omega
    have ew : ∀ j, w j=w i := by
      intro j
      apply Prod.ext
      · repeat' first | apply Prod.ext | exact e _ _
      · exact e _ _
    obtain ⟨τ,hτ⟩ := hσ i
    have he : ∀ j, j=i := by
      intro j
      apply Classical.byContradiction
      intro ne
      have hg := (hτ j).mpr ne
      rw [ew j] at hg
      exact (hτ i).mp hg rfl
    have hu : t≤1 := by
      apply Classical.byContradiction
      intro ng
      have hb := congrArg Fin.val (he ⟨1,by omega⟩)
      exact Nat.noConfusion hb
    rw [hn]
    omega
  · omega

/-- A Switched list on n variables gives a relative list on at most the
    same budget. All switch labels are drawn from the original n, and
    are allowed to coincide with other positions. -/
theorem extract (hw : Switched n t) :
    ∃ k, Relative n k ∧ t ≤ n*k + n*(n+1)/2 := by
  by_cases h : n ≤ 1
  · have he := tiny h hw
    exact ⟨0,empty n,by omega⟩
  obtain ⟨w,hσ⟩ := hw
  let σ := fun i => Classical.choose (hσ i)
  let f := fun i => (w i).1
  let s := fun i => (w i).2
  have hr : ∀ j i, R (evaluate (σ j) (f i)) (σ j (s i)) ↔ i ≠ j :=
    fun j => Classical.choose_spec (hσ j)
  have pass : ∀ i j, i ≠ j → Q (evaluate (σ j) (f i)) := by
    intro i j he
    rcases (hr j i).mpr he with ⟨p,_⟩ | ⟨q,_⟩
    · exact Or.inr p
    · exact q
  let test := fun i => decide (Q (evaluate (σ i) (f i)))
  let good := (List.finRange t).filter test
  let bad := (List.finRange t).filter fun i => !(test i)
  have ht : good.length + bad.length = t := by
    simpa only [List.length_finRange] using split_length test (List.finRange t)
  have hn : good.Nodup := (fin_nodup t).sublist List.filter_sublist
  have hb : bad.Nodup := (fin_nodup t).sublist List.filter_sublist
  have hg : ∀ i ∈ good, Q (evaluate (σ i) (f i)) :=
    fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  have hd : ∀ i ∈ bad, ¬Q (evaluate (σ i) (f i)) := by
    intro i hi
    simpa only [test,Bool.not_eq_true',decide_eq_false_iff_not] using
      (List.mem_filter.mp hi).2
  cases he : good with
  | nil =>
    have hu := bad_count bad hb f σ hd pass
    rw [he,List.length_nil] at ht
    exact ⟨1,single (by omega),by omega⟩
  | cons p ps =>
    have hu := bad_with_anchor bad hb f σ hd pass p (hg p (by rw [he]; simp))
    obtain ⟨k,hk,hv⟩ := groups f σ s hr (List.finRange n) good hn hg
      (fun i _ => List.mem_finRange _)
    rw [List.length_finRange] at hv
    exact ⟨k,hk,by omega⟩

/-- Any finite bound for arbitrary relative lists can be substituted.
    A bound that assumes complete links would not suffice here. -/
theorem transfer {U : Nat} (h : ∀ k, Relative n k → k ≤ U)
    (hw : Switched n t) : t ≤ n*U + n*(n+1)/2 := by
  obtain ⟨k,hk,he⟩ := extract hw
  exact Nat.le_trans he (Nat.add_le_add_right (Nat.mul_le_mul_left n (h k hk)) _)

end P1.Transfer

#print axioms P1.Transfer.extract
#print axioms P1.Transfer.transfer
