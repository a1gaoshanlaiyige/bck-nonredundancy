import StarColumn

/-!
# The data required of a near-complete star

The chart will be *proved*, not assumed. In particular this file
does not assume any accepted background row, any non-affine rank
bound, or any special form of the private failures. Only values of
actually used labels on the given witness list are constrained.
-/

namespace Erasure.Star

open P1.Spread
open P1 (Eight evaluate)
variable {n k h t : Nat} {m : Fin t → Mode}

def both (i j : Fin k) : Bits k := fun x => decide (x = i ∨ x = j)

/-- Data on private witnesses: all labels used in tests are read from
    the centre and the k paired arms, except possibly a common extra
    label. Repeated labels at any positions are allowed. At least 14
    clean arms supply every requested two-arm witness meeting them.
    No preassignment is required outside this witness list. -/
structure Frame (T : Table n t m) (k h : Nat) where
  tag : Fin n → Tag k
  pay : ∀ x, tag x = none → 1 ≤ h
  z : Fin t → Bool
  bits : Fin t → Bits k
  e : Fin t → Bool
  word : ∀ i j x, x ∈ cols (T.c j) →
    T.w i x = project (tag x) (z i) (bits i) (e i)
  clean : List (Fin k)
  distinct : clean.Nodup
  many : 14 ≤ clean.length
  complete : ∀ j ∈ clean, ∀ i, j ≠ i →
    ∃ r, z r = false ∧ bits r = both i j

namespace Frame
variable {T : Table n t m} (F : Frame T k h)

theorem reveal (b : Bits k) (base : b = origin ∨ ∃ i, b = single i)
    (arms : List (Fin k)) (ha : arms.length ≤ 10)
    (ban : List (Fin t)) (hb : ban.length ≤ 2) :
    ∃ r, r ∉ ban ∧ F.z r = false ∧ ∀ x ∈ arms, F.bits r x = b x := by
  have many := F.many
  have point : ∃ i, ∀ x ∈ arms, b x = single i x := by
    rcases base with rfl|⟨i,rfl⟩
    · have fresh : ∃ i ∈ F.clean, i ∉ arms := by
        apply Classical.byContradiction
        intro hn
        have sub : F.clean ⊆ arms := fun i hm =>
          Classical.byContradiction fun h => hn ⟨i,hm,h⟩
        have := size_of_subset F.distinct sub
        omega
      obtain ⟨i,_,new⟩ := fresh
      refine ⟨i,fun x hx => ?_⟩
      simp [origin,single,show x ≠ i by rintro rfl; contradiction]
    exact ⟨i,fun _ _ => rfl⟩
  obtain ⟨i,hpoint⟩ := point
  let L := keep F.clean fun j => j ≠ i ∧ j ∉ arms
  have enough : 3 ≤ L.length := by
    have sub : F.clean ⊆ L ++ i::arms := by
      intro x hx
      by_cases hi : x = i
      · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl hi)))
      by_cases hr : x ∈ arms
      · exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hr)))
      exact List.mem_append.mpr (Or.inl (kept.mpr ⟨hx,hi,hr⟩))
    have := size_of_subset F.distinct sub
    rw [List.length_append,List.length_cons] at this
    omega
  let R := fun j r => F.bits r = both i j
  apply Classical.byContradiction
  intro bad
  have lift : ∀ j ∈ L, ∃ r ∈ ban, R j r := by
    intro j hj
    obtain ⟨hc,hne,hout⟩ := kept.mp hj
    obtain ⟨r,hz,eq⟩ := F.complete j hc i hne
    refine ⟨r,?_,eq⟩
    apply Classical.byContradiction
    intro hr
    refine bad ⟨r,hr,hz,?_⟩
    intro x hx
    rw [eq,hpoint x hx]
    simp [both,single,show x ≠ j by rintro rfl; contradiction]
  have inj : ∀ j ∈ L, ∀ p ∈ L, ∀ r, R j r → R p r → j = p := by
    intro j hj p _ r h₁ h₂
    have eq := congrFun (h₁.symm.trans h₂) j
    simpa [both,(kept.mp hj).2.1] using eq.symm
  have := disjoint_charge L ban R (F.distinct.sublist List.filter_sublist) lift inj
  omega

end Frame

open Latin

private theorem exactLines (x a s b y u w v : Bool)
    (ok : P1.Q (x,a,s,b,y,u,w,v)) :
    one x a s ∧ one b y u ∧ one x b w ∧ one a y v := by
  simp only [P1.Q,P1.P,P1.target,Prod.mk.injEq] at ok
  unfold one
  grind

private theorem changeLast {x y z : Bool} (h : one x y z) : one z x y := by
  unfold one at *
  omega

private theorem changeMiddle {x y z : Bool} (h : one x y z) : one y x z := by
  unfold one at *
  omega

private theorem throughQ {D : Type} (c : Eight D) (q : D) (hq : q ∈ cols c) :
    ∃ i ∈ cols c, ∃ j ∈ cols c, ∀ σ : D → Bool,
      P1.Q (evaluate σ c) → one (σ q) (σ i) (σ j) := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  have ok (σ : D → Bool) (h : P1.Q (evaluate σ (x,a,s,b,y,u,w,v))) :=
    exactLines (σ x) (σ a) (σ s) (σ b) (σ y) (σ u) (σ w) (σ v) h
  simp only [cols,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨a,by simp [cols],s,by simp [cols],fun σ h => (ok σ h).1⟩
  · exact ⟨x,by simp [cols],s,by simp [cols],fun σ h => changeMiddle (ok σ h).1⟩
  · exact ⟨x,by simp [cols],a,by simp [cols],fun σ h => changeLast (ok σ h).1⟩
  · exact ⟨y,by simp [cols],u,by simp [cols],fun σ h => (ok σ h).2.1⟩
  · exact ⟨b,by simp [cols],u,by simp [cols],fun σ h => changeMiddle (ok σ h).2.1⟩
  · exact ⟨b,by simp [cols],y,by simp [cols],fun σ h => changeLast (ok σ h).2.1⟩
  · exact ⟨x,by simp [cols],b,by simp [cols],fun σ h => changeLast (ok σ h).2.2.1⟩
  · exact ⟨a,by simp [cols],y,by simp [cols],fun σ h => changeLast (ok σ h).2.2.2⟩

theorem through {D : Type} (m : Mode) (c : Eight D) (q : D) (hq : q ∈ cols c) :
    ∃ i ∈ cols c, ∃ j ∈ cols c, ∀ σ : D → Bool,
      accepts m (evaluate σ c) → one (σ q) (σ i) (σ j) := by
  have rev : base m (base m c) = c := by
    rcases c with ⟨x,a,s,b,y,u,w,v⟩
    unfold base
    split <;> rfl
  have hb : q ∈ cols (base m c) := cols_base m _ (show q ∈ cols (base m (base m c)) by rwa [rev])
  obtain ⟨i,hi,j,hj,ok⟩ := throughQ _ _ hb
  exact ⟨i,cols_base _ _ hi,j,cols_base _ _ hj,
    fun σ h => ok σ ((reduce _ _ _).mp h).1⟩

private theorem same_eval {D : Type} (c : Eight D) (a b : D → Bool)
    (h : ∀ x ∈ cols c, a x = b x) : evaluate a c = evaluate b c := by
  rcases c with ⟨x,y,z,w,r,s,t,u⟩
  simp only [evaluate,Prod.mk.injEq]
  repeat' first | constructor | exact h _ (by simp [cols])

theorem solve_eq : ∀ x y e : Bool, x.toNat+y.toNat+e.toNat = 1 → e = !(x || y) := by
  decide

variable {T : Table n t m}

/-- Outside skip, every witness agrees on used labels with one explicit
    rule for the spare. This still refers to the original table. -/
structure Trim (F : Frame T k h) where
  skip : List (Fin t)
  short : skip.length ≤ 1
  cost : skip.length ≤ h
  key : Rule k
  good : ∀ i, i ∉ skip → key.ok (F.z i) (F.bits i)
  fix : ∀ i, i ∉ skip → ∀ j x, x ∈ cols (T.c j) →
    T.w i x = read F.tag key (F.z i) (F.bits i) x

namespace Frame

variable (F : Frame T k h)

/-- A spare in a complete line is either forced zero (if repeated),
    or forced by the other two positions of that line. -/
theorem trim : Nonempty (Trim F) := by
  by_cases extra : ∃ j x, x ∈ cols (T.c j) ∧ F.tag x = none
  · obtain ⟨r,x,hx,he⟩ := extra
    obtain ⟨a,ha,b,hb,ok⟩ := through (m r) (T.c r) x hx
    have law (i) (hi : i ∉ [r]) : one (F.e i)
        (project (F.tag a) (F.z i) (F.bits i) (F.e i))
        (project (F.tag b) (F.z i) (F.bits i) (F.e i)) := by
      have ni : r ≠ i := fun e => hi (by simp [e])
      have hg := ok (T.w i) ((T.law i r).mpr ni)
      rw [F.word i r x hx,F.word i r a ha,F.word i r b hb,he] at hg
      exact hg
    have choose (u : Rule k) (good : ∀ i, i ∉ [r] → u.ok (F.z i) (F.bits i))
        (same : ∀ i, i ∉ [r] → F.e i = u.val (F.z i) (F.bits i)) : Nonempty (Trim F) := by
      refine ⟨[r],by simp,F.pay x he,u,good,?_⟩
      intro i hi j x hx
      exact (F.word i j x hx).trans
        (congrArg (project (F.tag x) (F.z i) (F.bits i)) (same i hi))
    by_cases twice : F.tag a = none ∨ F.tag b = none
    · apply choose Rule.zero (fun _ _ => trivial)
      intro i hi
      have hh := law i hi
      change F.e i = false
      cases h₁ : F.e i
      · rfl
      rcases twice with e|e <;> simp [one,e,project,h₁] at hh <;> omega
    obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp (fun e => twice (Or.inl e))
    obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp (fun e => twice (Or.inr e))
    have one' (i) (hi : i ∉ [r]) :
        one (u.val (F.z i) (F.bits i)) (v.val (F.z i) (F.bits i)) (F.e i) := by
      have hh := law i hi
      rw [hu,hv] at hh
      exact changeLast (changeLast hh)
    have eq (i) (hi : i ∉ [r]) :
        F.e i = (Rule.wire u v).val (F.z i) (F.bits i) := solve_eq _ _ _ (one' i hi)
    apply choose (Rule.wire u v) _ eq
    intro i hi
    have hg := one' i hi
    rw [eq i hi] at hg
    exact hg
  refine ⟨[],by simp,by simp,Rule.zero,fun _ _ => trivial,?_⟩
  intro i _ j x hx
  rw [F.word i j x hx]
  unfold read
  cases eq : F.tag x with
  | none => exact (extra ⟨j,x,hx,eq⟩).elim
  | some _ => rfl

end Frame

namespace Trim

variable {F : Frame T k h} (U : Trim F)

def row (i : Fin t) : Fin n → Bool :=
  if i ∈ U.skip then T.w i else read F.tag U.key (F.z i) (F.bits i)

def adapted : Table n t m where
  c := T.c
  w := U.row
  law i j := by
    unfold row
    split
    · exact T.law i j
    next hi =>
      rw [← same_eval (T.c j) (T.w i) _ (U.fix i hi j)]
      exact T.law i j

theorem off {i} (hi : i ∉ U.skip) :
    U.adapted.w i = read F.tag U.key (F.z i) (F.bits i) := by
  simp [adapted,row,hi]

private def localRefs (q : Fin n → Tag k) (l : List (Fin n)) :=
  l.flatMap fun x => refs (q x)

private theorem localRefs_size (q : Fin n → Tag k) (l : List (Fin n)) :
    (localRefs q l).length ≤ l.length := by
  induction l with
  | nil => simp [localRefs]
  | cons a l ih =>
    unfold localRefs at *
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have := refs_size (q a)
    omega

/-- Every prescribed test accepts the synthetic origin and all
    synthetic singleton rows. Only ten arms need be pinned at once. -/
theorem seed (b : Bits k) (hb : b = origin ∨ ∃ i, b = single i) :
    U.key.ok false b ∧ U.adapted.Pass (read F.tag U.key false b) := by
  have hk := U.short
  have good : U.key.ok false b := by
    obtain ⟨r,hr,hz,hcopy⟩ := F.reveal b hb U.key.refs
      (Nat.le_trans U.key.size (by decide)) U.skip (by omega)
    have ok := U.good r hr
    rw [hz] at ok
    exact (U.key.copy hcopy).2.mp ok
  refine ⟨good,?_⟩
  intro i
  let R := localRefs F.tag (cols (T.c i))
  have len : (cols (T.c i)).length = 8 := by
    rcases T.c i with ⟨_,_,_,_,_,_,_,_⟩
    rfl
  have aux : R.length ≤ 8 := Nat.le_trans (localRefs_size F.tag (cols (T.c i))) (Nat.le_of_eq len)
  obtain ⟨j,hj,hz,eq⟩ := F.reveal b hb (U.key.refs ++ R)
    (by rw [List.length_append]; have := U.key.size; omega) (i::U.skip)
    (by rw [List.length_cons]; omega)
  have sep : j ≠ i ∧ j ∉ U.skip :=
    ⟨fun h => hj (List.mem_cons.mpr (Or.inl h)),fun h => hj (List.mem_cons.mpr (Or.inr h))⟩
  have act := (U.adapted.law j i).mpr (Ne.symm sep.1)
  rw [U.off sep.2,hz] at act
  have spare := (U.key.copy (b := F.bits j) (d := b)
    (fun a ha => eq _ (List.mem_append.mpr (Or.inl ha)))).1
  have transfer : evaluate (read F.tag U.key false (F.bits j)) (T.c i) =
      evaluate (read F.tag U.key false b) (T.c i) := by
    apply same_eval
    intro x hx
    apply read_copy _ _ spare
    intro a ha
    exact eq _ (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨x,hx,ha⟩)))
  change accepts _ (evaluate _ (T.c i)) at act ⊢
  rwa [← transfer]

def chart : Chart U.adapted k h where
  skip := U.skip
  cost := U.cost
  top := F.z
  I i := support (F.bits i)
  O := read F.tag U.key false origin
  S a := read F.tag U.key false (single a)
  pass := (U.seed _ (Or.inl rfl)).2
  singles a := (U.seed _ (Or.inr ⟨a,rfl⟩)).2
  low i hi hz := by
    have ok := U.good i hi
    rw [hz] at ok
    rw [U.off hi,hz]
    exact read_low _ (U.seed _ (Or.inl rfl)).1
      (fun a => (U.seed _ (Or.inr ⟨a,rfl⟩)).1) ok
  high i hi hz := by
    rw [U.off hi,hz,read_high]
    exact read_compatible _ (U.seed _ (Or.inl rfl)).1
      (fun a => (U.seed _ (Or.inr ⟨a,rfl⟩)).1)
  same i j hi hj hz hz' := by
    rw [U.off hi,U.off hj,hz,hz',read_high,read_high _ _ (F.bits j)]

end Trim

/-- The private upper bound conditional on the star data. The
    existence of this structure in a large extremal table is a
    separate stability result, not a consequence formalized here. -/
theorem Frame.upper (F : Frame T k h) :
    t ≤ Anchor.bin k+h ∨ t = Anchor.bin k+h+1 ∧ countP1 m ≤ h+1 := by
  obtain ⟨U⟩ := F.trim
  exact U.chart.upper

/-- In the presence of the stated stability implication, this is
    the exact private criterion, with a prescribed mode at each row. -/
theorem private_iff (m : Fin t → Mode) (hk : 0 < k) (pay : 2*k+1+h ≤ n)
    (stability : Anchor.bin k ≤ t → Private n t m →
      ∃ T : Table n t m, Nonempty (Frame T k h)) :
    Private n t m ↔ t ≤ Anchor.bin k+h ∨ t = Anchor.bin k+h+1 ∧ countP1 m ≤ h+1 := by
  refine ⟨?_,attain m hk pay⟩
  intro hf
  by_cases light : t < Anchor.bin k
  · exact Or.inl (by omega)
  obtain ⟨_,⟨F⟩⟩ := stability (by omega) hf
  exact F.upper

end Erasure.Star

#print axioms Erasure.Star.Frame.reveal
#print axioms Erasure.Star.Frame.trim
#print axioms Erasure.Star.Trim.seed
#print axioms Erasure.Star.Frame.upper
#print axioms Erasure.Star.private_iff
