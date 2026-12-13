import OrderedCore

/-!
# One-step spreading for a punctured permutation

Do not forget the zero common line sum obtained by clearing the
diagonal. A side of size ≥ 2q/3 forces a partner of size ≥ q/6
in every incident test. If no side is that large, a corner of
size ≥ q forces a partner of size ≥ q/6 instead. The roles are
tagged separately, even when a Boolean variable occurs in both.

Partners are distinct *across tests*, by uniqueness of undirected
nonaligned pairs. The argument uses no degree count within a test.
-/

namespace P1.Rigid
noncomputable section
open Classical P1.Trace P1.Spread
variable {A I : Type}

def corners : Eight A → List A
  | (x,a,_,b,y,_,_,_) => [x,a,b,y]

def sides : Eight A → List A
  | (_,_,s,_,_,u,w,v) => [s,u,w,v]

def Roles (tag : A → Bool) (c : Eight A) : Prop :=
  (∀ a ∈ corners c, tag a = false) ∧ (∀ a ∈ sides c, tag a = true)

def Neighbor (c : Eight A) (i j : A) := (i,j) ∈ pairs c ∨ (j,i) ∈ pairs c

def Distinct (c : I → Eight A) (r : List I) : Prop :=
  ∀ i ∈ r, ∀ j ∈ r, ∀ x y, Neighbor (c i) x y → Neighbor (c j) x y → i = j

def Balanced (c : Eight A) (f : A → Rat) : Prop :=
  let (x,a,s,b,y,u,w,v) := c
  f x + f a + f s = 0 ∧ f b + f y + f u = 0 ∧
    f x + f b + f w = 0 ∧ f a + f y + f v = 0

def Tight (c : Eight A) (M : A × A → Rat) :=
  ∀ j, Balanced c (fun i => M (i,j)) ∧ Balanced c (fun i => M (j,i))

theorem closed_tight (c : Eight A) : Closed (Tight c) := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  constructor
  · intro j; simp [Balanced,Rat.add_zero]
  · intro f g k hf hg j
    specialize hf j; specialize hg j
    simp only [Balanced,axpy] at *
    grind

private theorem partition {c : Eight A} {i : A} :
    i ∈ slots c ↔ i ∈ corners c ∨ i ∈ sides c := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  simp [slots,corners,sides]
  grind

private theorem neighbor_mem {c : Eight A} {i j : A}
    (h : Neighbor c i j) : j ∈ slots c :=
  h.elim (fun e => (pairs_mem e).2) (fun e => (pairs_mem e).1)

theorem side_step {c : Eight A} {i : A} {q : Rat} {f : A → Rat}
    (hf : Balanced c f) (hi : i ∈ sides c)
    (hi' : ¬Small (2*q) (3*f i)) :
    ∃ j, Neighbor c i j ∧ ¬ Small q (6*f j) := by
  apply Classical.byContradiction
  intro he
  have sm : ∀ j, Neighbor c i j → Small q (6*f j) :=
    fun j hj => Classical.byContradiction (fun hl => he ⟨j,hj,hl⟩)
  clear he
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  simp only [sides,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · have h1 := sm b (by simp [Neighbor,pairs])
    have h2 := sm y (by simp [Neighbor,pairs])
    have h3 := sm w (by simp [Neighbor,pairs])
    have h4 := sm v (by simp [Neighbor,pairs])
    simp only [Balanced,Small] at *
    grind
  · have h1 := sm x (by simp [Neighbor,pairs])
    have h2 := sm w (by simp [Neighbor,pairs])
    have h3 := sm a (by simp [Neighbor,pairs])
    have h4 := sm v (by simp [Neighbor,pairs])
    simp only [Balanced,Small] at *
    grind
  · have h1 := sm a (by simp [Neighbor,pairs])
    have h2 := sm s (by simp [Neighbor,pairs])
    have h3 := sm y (by simp [Neighbor,pairs])
    have h4 := sm u (by simp [Neighbor,pairs])
    simp only [Balanced,Small] at *
    grind
  · have h1 := sm x (by simp [Neighbor,pairs])
    have h2 := sm s (by simp [Neighbor,pairs])
    have h3 := sm b (by simp [Neighbor,pairs])
    have h4 := sm u (by simp [Neighbor,pairs])
    simp only [Balanced,Small] at *
    grind

theorem corner_step {c : Eight A} {i : A} {q : Rat} {f : A → Rat}
    (hf : Balanced c f) (hi : i ∈ corners c)
    (hs : ∀ j ∈ sides c, Small (2*q) (3*f j)) (hi' : ¬Small q (f i)) :
    ∃ j, Neighbor c i j ∧ ¬ Small q (6*f j) := by
  apply Classical.byContradiction
  intro he
  have sm : ∀ j, Neighbor c i j → Small q (6*f j) :=
    fun j hj => Classical.byContradiction (fun hl => he ⟨j,hj,hl⟩)
  clear he
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · have h1 := sm y (by simp [Neighbor,pairs])
    have h2 := sm v (by simp [Neighbor,pairs])
    have h3 := hs s (by simp [sides])
    simp only [Balanced,Small] at *
    grind
  · have h1 := sm b (by simp [Neighbor,pairs])
    have h2 := sm w (by simp [Neighbor,pairs])
    have h3 := hs s (by simp [sides])
    simp only [Balanced,Small] at *
    grind
  · have h1 := sm a (by simp [Neighbor,pairs])
    have h2 := sm v (by simp [Neighbor,pairs])
    have h3 := hs u (by simp [sides])
    simp only [Balanced,Small] at *
    grind
  · have h1 := sm x (by simp [Neighbor,pairs])
    have h2 := sm w (by simp [Neighbor,pairs])
    have h3 := hs u (by simp [sides])
    simp only [Balanced,Small] at *
    grind

/-- A lower degree d gives d distinct high partners. In particular no
    factor is lost to position multiplicity within any one clause. -/
theorem many {l : List A} {r : List I} {c : I → Eight A} {tag : A → Bool}
    (hr : r.Nodup) (hc : Covers c l r) (hu : Distinct c r)
    (hrole : ∀ i ∈ r, Roles tag (c i))
    {f : A → Rat} (hf : ∀ i ∈ r, Balanced (c i) f)
    {q : Rat} (hq : 0 < q) {a : A} (ha : a ∈ l) (ht : ¬Small q (f a))
    {d : Nat} (hd : ∀ a ∈ l, d ≤ degree c r a) :
    d ≤ (high l q (fun z => 6*f z)).length := by
  have charge : ∀ x ∈ l, (∀ i ∈ r, x ∈ slots (c i) →
      ∃ y, Neighbor (c i) x y ∧ ¬ Small q (6*f y)) →
      d ≤ (high l q (fun z => 6*f z)).length := by
    intro x hx hx'
    apply Nat.le_trans (hd x hx)
    apply disjoint_charge _ _ (fun i y => Neighbor (c i) x y)
      (hr.sublist List.filter_sublist)
    · intro i hi
      obtain ⟨he,hb⟩ := kept.mp hi
      obtain ⟨y,hy,hg⟩ := hx' i he hb
      exact ⟨y,kept.mpr ⟨hc i he _ (neighbor_mem hy),hg⟩,hy⟩
    · intro i hi j hj
      exact hu i (kept.mp hi).1 j (kept.mp hj).1 x
  by_cases he : ∃ b ∈ l, tag b = true ∧ ¬Small (2*q) (3*f b)
  · obtain ⟨b,hb,htb,hh⟩ := he
    apply charge b hb
    intro i hi hh'
    have e := (partition.mp hh').resolve_left
      (fun h => Bool.false_ne_true ((hrole i hi).1 b h |>.symm.trans htb))
    exact side_step (hf i hi) e hh
  · apply charge a ha
    intro i hi h
    have hs : ∀ j ∈ sides (c i), Small (2*q) (3*f j) := by
      intro j hj
      exact Classical.byContradiction fun h' =>
        he ⟨j,hc i hi _ (partition.mpr (.inr hj)),(hrole i hi).2 j hj,h'⟩
    have e : a ∈ corners (c i) := by
      apply (partition.mp h).resolve_right
      intro h'
      have hm := hs _ h'
      unfold Small at ht hm
      grind
    exact corner_step (hf i hi) e hs ht

private theorem sq_lower (x q : Rat) (h : 0 < q) (hx : ¬Small q x) :
    q*q ≤ x*x := by
  by_cases he : q ≤ x
  · have h₁ := Rat.mul_le_mul_of_nonneg_right he (Rat.le_of_lt h)
    have h₂ := Rat.mul_le_mul_of_nonneg_left he (Rat.le_trans (Rat.le_of_lt h) he)
    exact Rat.le_trans h₁ h₂
  · unfold Small at hx
    have ht : q ≤ -x := by grind
    have h₁ := Rat.mul_le_mul_of_nonneg_right ht (Rat.le_of_lt h)
    have h₂ := Rat.mul_le_mul_of_nonneg_left ht (Rat.le_trans (Rat.le_of_lt h) ht)
    exact Rat.le_trans (Rat.le_trans h₁ h₂) (by grind)

private theorem sum_keep (l : List A) (p : A → Prop) (f : A → Rat)
    (hn : ∀ a, 0 ≤ f a) : sum (keep l p) f ≤ sum l f := by
  unfold keep
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    have := hn a
    rw [List.filter_cons]
    split <;> rw [sum] <;> (try rw [sum]) <;> grind

private theorem scalar {l : List A} {r : List I} {c : I → Eight A}
    (hr : r.Nodup) (hc : Covers c l r) (hu : Distinct c r)
    {tag : A → Bool} (hrole : ∀ i ∈ r, Roles tag (c i))
    {f : A → Rat} (hf : ∀ i ∈ r, Balanced (c i) f)
    {d : Nat} (hd : ∀ a ∈ l, d ≤ degree c r a)
    (a : A) (ha : a ∈ l) :
    ((d : Nat):Rat) * (f a * f a) ≤ ((6 * 6 : Nat):Rat) * dot l f f := by
  let D := ((6 * 6 : Nat):Rat)
  by_cases he : f a = 0
  · rw [he,Rat.zero_mul,Rat.mul_zero]
    exact Rat.mul_nonneg Rat.natCast_nonneg (nonneg l (fun _ _ => square _))
  let q := if 0 < f a then f a else -f a
  have ht : 0 < q ∧ ¬Small q (f a) ∧ f a*f a = q*q := by
    unfold q Small
    split <;> grind
  let U := high l q (fun z => 6*f z)
  have hU : d ≤ U.length := many hr hc hu hrole hf ht.1 ha ht.2.1 hd
  have lower := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hU) (square (f a))
  rw [←const_sum] at lower
  let g := fun z => D * (f z*f z)
  have hg : ∀ z ∈ U, f a*f a ≤ g z := by
    intro z hz
    have hm : ¬Small q (6*f z) := (kept.mp hz).2
    rw [ht.2.2]
    apply Rat.le_trans (sq_lower _ _ ht.1 hm)
    unfold g D
    rw [Rat.natCast_mul,show ((6:Nat) : Rat) = 6 by decide]
    grind
  rw [dot,←times]
  exact Rat.le_trans (Rat.le_trans lower (mono U hg))
    (sum_keep _ _ g (fun z => Rat.mul_nonneg Rat.natCast_nonneg (square _)))

/-- Tensoring the scalar estimate does not require a tensor basis.
    Just apply it down a column and along each resulting row. -/
theorem double {l : List A} {r : List I} {c : I → Eight A}
    (hr : r.Nodup) (hc : Covers c l r) (hu : Distinct c r)
    {tag : A → Bool} (hrole : ∀ i ∈ r, Roles tag (c i))
    {M : A × A → Rat} (hf : ∀ i ∈ r, Tight (c i) M)
    {d : Nat} (hd : ∀ a ∈ l, d ≤ degree c r a)
    (z : A × A) (hz : z ∈ cart l l) :
    ((d * d : Nat):Rat) * (M z * M z) ≤
      (((6 * 6) * (6 * 6) : Nat):Rat) * dot (cart l l) M M := by
  rcases z with ⟨x,y⟩
  have ⟨hx,hy⟩ := (cart_mem _ _ _ _).mp hz
  let D := ((d : Nat):Rat)
  let C := ((6 * 6 : Nat):Rat)
  have h₁ := scalar hr hc hu hrole (f:=fun u => M (u,y))
    (fun i hi => (hf i hi y).1) hd x hx
  have h₂ : D * dot l (fun u => M (u,y)) (fun u => M (u,y)) ≤ C * dot (cart l l) M M := by
    rw [dot,dot,cart_sum,←times,←times]
    apply mono
    intro u _
    exact scalar hr hc hu hrole (f:=fun v => M (u,v)) (fun i hi => (hf i hi u).2) hd y hy
  have hD : 0 ≤ D := Rat.natCast_nonneg
  have hC : 0 ≤ C := Rat.natCast_nonneg
  rw [Rat.natCast_mul, Rat.natCast_mul (6 * 6),Rat.mul_assoc, Rat.mul_assoc]
  have h₃ := Rat.mul_le_mul_of_nonneg_left h₁ hD
  rw [←Rat.mul_assoc D C,Rat.mul_comm D C,Rat.mul_assoc C D] at h₃
  exact Rat.le_trans h₃ (Rat.mul_le_mul_of_nonneg_left h₂ hC)

end
end P1.Rigid

#print axioms P1.Rigid.many
#print axioms P1.Rigid.double
