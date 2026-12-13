import OrderedUpper

/-!
# Ordered chains for the switched predicate R₁

The extraction is proved for triangular tests, not obtained by applying
an unordered result to the whole chain. A witness that fails Q is tested
by homogeneous quadratic equations. We can take it nonzero even at time
zero, so the exact cost is n(n+1)/2, without a constant coordinate.

Every remaining test must reject with the switch off. The subsequence
for any one switch label is therefore an ordered relative P₁ list.
-/

namespace P1

def OrderedSwitch (n t : Nat) : Prop :=
  ∃ f : Fin t → Eight (Fin n) × Fin n, ∀ i, ∃ σ : Fin n → Bool,
    ¬ R (evaluate σ (f i).1) (σ (f i).2) ∧
    ∀ j, j < i → R (evaluate σ (f j).1) (σ (f j).2)

theorem Switched.ordered {n t : Nat} (h : Switched n t) : OrderedSwitch n t := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,fun i => ?_⟩
  obtain ⟨σ,hσ⟩ := hf i
  exact ⟨σ,fun e => (hσ i).mp e rfl,fun j hj => (hσ j).mpr (by omega)⟩

namespace OrderedSwitch
open P1.Trace P1.Spread P1.Dynamic
variable {n t : Nat}

private theorem forget {z : Word} {b : Bool} (h : R z b) : Q z :=
  h.elim (fun e => Or.inr e.1) And.left

private theorem constant_bad (b : Bool) (w : Eight (Fin n)) :
    ¬Q (evaluate (fun _ => b) w) := by
  rcases w with ⟨x,a,s,y,z,u,r,v⟩
  change ¬Q (b,b,b,b,b,b,b,b)
  cases b <;> simp [Q,P,target]

private theorem nonzero (h : OrderedSwitch n t) :
    ∃ w : Fin t → Eight (Fin n), ∃ s : Fin t → Fin n, ∃ σ : Fin t → Fin n → Bool,
      ∀ i, (∃ a, σ i a = true) ∧ ¬R (evaluate (σ i) (w i)) (σ i (s i)) ∧
        ∀ j, j < i → R (evaluate (σ i) (w j)) (σ i (s j)) := by
  obtain ⟨f,hf⟩ := h
  have hx : ∀ i, ∃ σ : Fin n → Bool, (∃ a, σ a = true) ∧
      ¬R (evaluate σ (f i).1) (σ (f i).2) ∧
      ∀ j, j < i → R (evaluate σ (f j).1) (σ (f j).2) := by
    intro i
    obtain ⟨σ,hr,hp⟩ := hf i
    by_cases he : ∃ a, σ a = true
    · exact ⟨σ,he,hr,hp⟩
    · have hz : σ = fun _ => false :=
        funext fun a => (Bool.not_eq_true _).mp fun e => he ⟨a,e⟩
      subst σ
      exact ⟨fun _ => true,⟨(f i).2,rfl⟩,fun e => constant_bad true _ (forget e),
        fun j hj => (constant_bad false _ (forget (hp j hj))).elim⟩
  exact ⟨fun i => (f i).1,fun i => (f i).2,
    fun i => Classical.choose (hx i),fun i => Classical.choose_spec (hx i)⟩

set_option synthInstance.maxSize 1024 in
local instance wordDec : DecidableEq Word := inferInstance

private def bit (b : Bool) : Nat := if b then 1 else 0

private theorem bit_cast (b : Bool) : ((bit b : Nat) : Rat) = digit b := by
  cases b <;> rfl

private theorem table : ∀ x a s b y u w v : Bool, Q (x,a,s,b,y,u,w,v) ↔
    bit x + bit a + bit s = 1 ∧ bit b + bit y + bit u = 1 ∧
    bit x + bit b + bit w = 1 ∧ bit a + bit y + bit v = 1 ∧
    bit s * bit u = 0 := by decide

private def Valid (c : Eight (Fin n)) (M : Fin n × Fin n → Rat) : Prop :=
  let (x,a,s,b,y,u,w,v) := c
  (∀ j, M (x,j)+M (a,j)+M (s,j) = M (j,j) ∧
        M (b,j)+M (y,j)+M (u,j) = M (j,j) ∧
        M (x,j)+M (b,j)+M (w,j) = M (j,j) ∧
        M (a,j)+M (y,j)+M (v,j) = M (j,j)) ∧ M (s,u) = 0

private theorem valid_iff (c : Eight (Fin n)) {σ : Fin n → Bool}
    (h : ∃ a, σ a = true) : Valid c (raw σ) ↔ Q (evaluate σ c) := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  rw [evaluate,table]
  simp only [←Rat.natCast_inj]
  simp only [Rat.natCast_add,Rat.natCast_mul,bit_cast,show ((1:Nat):Rat)=1 by rfl,show ((0:Nat):Rat)=0 by rfl]
  constructor
  · rintro ⟨hs,hz⟩
    obtain ⟨j,hj⟩ := h
    specialize hs j
    simp only [raw,hj,show digit true = 1 by rfl,Rat.mul_one] at hs
    exact ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,hz⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
    refine ⟨?_,h₅⟩
    intro j
    simp only [raw,←Rat.add_mul,h₁,h₂,h₃,h₄]
    cases σ j <;> simp [digit]

private theorem closed_valid (c : Eight (Fin n)) : Closed (Valid c) := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  constructor
  · simp [Valid,Rat.add_zero]
  · intro M N k hm hn
    obtain ⟨h₁,h₂⟩ := hm
    obtain ⟨h₃,h₄⟩ := hn
    refine ⟨?_,by simp only [axpy,h₂,h₄,Rat.mul_zero,Rat.add_zero]⟩
    intro j
    specialize h₁ j
    specialize h₃ j
    unfold axpy
    grind

private def Sym (M : Fin n × Fin n → Rat) := ∀ i j, M (i,j) = M (j,i)

private theorem sym_raw (σ : Fin n → Bool) : Sym (raw σ) :=
  fun _ _ => Rat.mul_comm _ _

private theorem sym_add (M N : Fin n × Fin n → Rat) (k : Rat)
    (h : Sym M) (g : Sym N) : Sym (axpy M N k) := by
  intro i j
  simp only [axpy]
  rw [h i j,g i j]

private def Pass (c : Eight (Fin n)) (M : Fin n × Fin n → Rat) := Sym M ∧ Valid c M
private def Miss (c : Eight (Fin n)) (M : Fin n × Fin n → Rat) := Sym M ∧ ¬Valid c M

private theorem closed_pass (c : Eight (Fin n)) : Closed (Pass c) :=
  ⟨⟨fun _ _ => rfl,(closed_valid c).1⟩,fun _ _ _ h g =>
    ⟨sym_add _ _ _ h.1 g.1,(closed_valid c).2 _ _ _ h.2 g.2⟩⟩

private theorem stable_miss (c : Eight (Fin n)) (M N : Fin n × Fin n → Rat)
    (k : Rat) (h : Miss c M) (g : Pass c N) : Miss c (axpy M N k) := by
  refine ⟨sym_add _ _ _ h.1 g.1,?_⟩
  intro he
  have eq : axpy (axpy M N k) N (-k) = M := by funext z; unfold axpy; grind
  exact h.2 (eq ▸ (closed_valid c).2 _ _ (-k) he g.2)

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

private theorem bad_bound (r : List (Fin t)) (hn : r.Nodup)
    (w : Fin t → Eight (Fin n)) (σ : Fin t → Fin n → Bool)
    (nz : ∀ i, ∃ a, σ i a = true)
    (bad : ∀ i ∈ r, ¬Q (evaluate (σ i) (w i)))
    (pass : ∀ i j, j < i → Q (evaluate (σ i) (w j))) :
    r.length ≤ n*(n+1)/2 := by
  have ht : Tri (fun i => Pass (w i)) (fun i => Miss (w i)) r
      (fun i => raw (σ i)) := by
    intro i hi
    exact ⟨⟨sym_raw _,fun e => bad i hi ((valid_iff _ (nz i)).mp e)⟩,fun j _ he =>
      ⟨sym_raw _,(valid_iff _ (nz i)).mpr (pass i j he)⟩⟩
  obtain ⟨s,V,_,_,hl,hv,hz⟩ :=
    clear_tri _ _ (fun i => closed_pass (w i)) (fun i => stable_miss (w i))
      r hn _ ht (triangle n)
  have empty : s = [] := by
    apply Classical.byContradiction
    intro h
    have he := List.length_pos_iff.mpr h
    let i := s.get ⟨0,he⟩
    have hi : i ∈ s := s.get_mem _
    obtain ⟨hs,hm⟩ := (hv i hi).1
    have eq : V i = fun _ => 0 := by
      funext z
      obtain ⟨a,b⟩ := z
      by_cases ha : a ≤ b
      · exact hz i hi _ (mem_triangle _ _ ha)
      · rw [hs a b]; exact hz i hi _ (mem_triangle _ _ (by omega))
    rw [eq] at hm
    exact hm (closed_valid _).1
  rw [empty,List.length_nil] at hl
  have := length_triangle n
  omega

private theorem sorted (m : Nat) : (List.finRange m).Pairwise (fun x y => x < y) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj he
  rw [List.getElem_finRange,List.getElem_finRange]
  exact he

private theorem split_length {U : Type} (p : U → Bool) (l : List U) :
    (l.filter p).length + (l.filter fun x => !(p x)).length = l.length := by
  simpa using (List.filter_append_perm p l).length_eq

private theorem group (l : List (Fin t)) (hl : l.Pairwise (fun x y => x < y))
    (w : Fin t → Eight (Fin n)) (σ : Fin t → Fin n → Bool) (s : Fin t → Fin n)
    (hσ : ∀ i, ¬R (evaluate (σ i) (w i)) (σ i (s i)) ∧
      ∀ j, j < i → R (evaluate (σ i) (w j)) (σ i (s j)))
    (good : ∀ i ∈ l, Q (evaluate (σ i) (w i)))
    (b : Fin n) (hs : ∀ i ∈ l, s i = b) : Ordered n l.length := by
  refine ⟨fun i => w (l.get i), ?_⟩
  intro i
  have hi := l.get_mem i
  have hf := (hσ (l.get i)).1
  have off : σ (l.get i) (s (l.get i)) = false :=
    (Bool.not_eq_true _).mp (fun e => hf (.inr ⟨good _ hi,e⟩))
  refine ⟨σ (l.get i),(good _ hi).resolve_right (fun p => hf (.inl ⟨p,off⟩)),?_⟩
  intro j hj
  have he : l.get j < l.get i :=
    List.pairwise_iff_getElem.mp hl j.val i.val j.isLt i.isLt hj
  have hx := (hσ (l.get i)).2 (l.get j) he
  have hb := (hs _ (l.get_mem j)).trans (hs _ hi).symm
  rw [hb,off] at hx
  exact hx.elim And.left (fun h => Bool.false_ne_true h.2 |>.elim)

private theorem groups (w : Fin t → Eight (Fin n))
    (σ : Fin t → Fin n → Bool) (s : Fin t → Fin n)
    (hσ : ∀ i, ¬R (evaluate (σ i) (w i)) (σ i (s i)) ∧
      ∀ j, j < i → R (evaluate (σ i) (w j)) (σ i (s j)))
    (b : List (Fin n)) (l : List (Fin t)) (hl : l.Pairwise (fun x y => x < y))
    (good : ∀ i ∈ l, Q (evaluate (σ i) (w i)))
    (hs : ∀ i ∈ l, s i ∈ b) : ∃ k, Ordered n k ∧ l.length ≤ b.length*k := by
  induction b generalizing l with
  | nil =>
    cases l with
    | nil => exact ⟨0,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩, Nat.le_refl _⟩
    | cons a l => have hh := hs a (by simp); simp at hh
  | cons x b ih =>
    let p := fun i => decide (s i=x)
    let a := l.filter p
    let r := l.filter fun i => !(p i)
    have hg : Ordered n a.length := by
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

/-- An ordered version of switch extraction. The target is now only
    required to be a relative rejection on the tests in the extracted
    group, and to pass all earlier tests of that same group. -/
theorem extract (h : OrderedSwitch n t) :
    ∃ k, Ordered n k ∧ t ≤ n*k + n*(n+1)/2 := by
  obtain ⟨w,s,σ,hσ⟩ := nonzero h
  let test := fun i => decide (Q (evaluate (σ i) (w i)))
  let good := (List.finRange t).filter test
  let bad := (List.finRange t).filter fun i => !(test i)
  have ht : good.length + bad.length = t := by
    simpa only [List.length_finRange] using split_length test (List.finRange t)
  have hn : good.Pairwise (fun x y => x < y) := (sorted t).filter _
  have hb : bad.Nodup := (Ordered.indices t).sublist List.filter_sublist
  have hg : ∀ i ∈ good, Q (evaluate (σ i) (w i)) :=
    fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  have hd : ∀ i ∈ bad, ¬Q (evaluate (σ i) (w i)) := by
    intro i hi
    simpa only [test,Bool.not_eq_true',decide_eq_false_iff_not] using
      (List.mem_filter.mp hi).2
  have hb' := bad_bound bad hb w σ (fun i => (hσ i).1) hd
    (fun i j e => forget ((hσ i).2.2 j e))
  obtain ⟨k,hk,he⟩ := groups w σ s (fun i => (hσ i).2) (List.finRange n) good
    hn hg (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at he
  exact ⟨k,hk,by omega⟩

theorem cube {U : Nat} (h : OrderedSwitch n t)
    (bound : ∀ k, Ordered n k → k^3 ≤ U * n^4) :
    (t - n*(n+1)/2)^3 ≤ U * n^7 := by
  obtain ⟨k,hk,ht⟩ := extract h
  calc
    (t - n*(n+1)/2)^3 ≤ (n*k)^3 :=
      Nat.pow_le_pow_left (by omega) _
    _ = n^3 * k^3 := Nat.mul_pow _ _ _
    _ ≤ n^3 * (U * n^4) := Nat.mul_le_mul_left _ (bound k hk)
    _ = U * n^7 := by grind

theorem upper (h : OrderedSwitch n t) :
    (t - n*(n+1)/2)^3 ≤ 2048 * 81^(n.log2.log2+1) * n^7 :=
  cube h (fun _ => Ordered.upper)

theorem upper_log (h : OrderedSwitch n t) :
    (t - n*(n+1)/2)^3 ≤ 2^18 * (n.log2+1)^7 * n^7 :=
  cube h (fun _ => Ordered.upper_log)

/-- With no subtraction or truncated difference, the same exponent
    7/3 is visible up to a power of the binary logarithm. -/
theorem plain (h : OrderedSwitch n t) :
    t^3 ≤ 2^21 * (n.log2+1)^7 * n^7 := by
  have h₀ : n*(n+1)/2 ≤ n^2 := by
    rw [Nat.pow_two, Nat.mul_succ]
    have hm : n ≤ n*n := by
      cases n with
      | zero => exact Nat.le_refl _
      | succ a => rw [Nat.mul_succ]; omega
    omega
  by_cases ht : t ≤ 2*n^2
  · have h₁ : n^6 ≤ n^7 := by
      by_cases hz : n=0
      · simp [hz]
      · exact Nat.pow_le_pow_right (by omega) (by decide)
    have h₂ : 1 ≤ (n.log2+1)^7 := Nat.one_le_pow _ _ (by omega)
    calc
      t^3 ≤ (2*n^2)^3 := Nat.pow_le_pow_left ht _
      _ = 8*n^6 := by grind
      _ ≤ 2^21 * (n.log2+1)^7 * n^7 := Nat.mul_le_mul (by omega) h₁
  · calc
      t^3 ≤ (2*(t - n*(n+1)/2))^3 := Nat.pow_le_pow_left (by omega) _
      _ = 2^3 * (t - n*(n+1)/2)^3 := Nat.mul_pow _ _ _
      _ ≤ 2^3 * (2^18 * (n.log2+1)^7 * n^7) :=
        Nat.mul_le_mul_left _ (upper_log h)
      _ = 2^21 * (n.log2+1)^7 * n^7 := by simp only [←Nat.mul_assoc]

end OrderedSwitch
end P1

#print axioms P1.Switched.ordered
#print axioms P1.OrderedSwitch.extract
#print axioms P1.OrderedSwitch.upper
#print axioms P1.OrderedSwitch.upper_log
#print axioms P1.OrderedSwitch.plain
