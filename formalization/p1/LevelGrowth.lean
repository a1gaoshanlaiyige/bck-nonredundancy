import LocalPairs

/-!
# Spreading on a minimum-degree core

If U is a level set of a flow on the raw labels of the core, every
clause meeting U has a private pair at one third of that level.
Iteration costs a factor 9 in the squared-norm estimate per round, but
halves the missing exponent. All estimates are finite.
-/

namespace P1.Spread
noncomputable section
open Classical P1.Trace
variable {A B I : Type}

def keep (l : List A) (p : A → Prop) := l.filter (fun a => decide (p a))

theorem kept {l : List A} {p : A → Prop} {a : A} :
    a ∈ keep l p ↔ a ∈ l ∧ p a := by simp [keep]

theorem disjoint_charge (l : List A) (r : List B)
    (R : A → B → Prop) (hl : l.Nodup)
    (lift : ∀ i ∈ l, ∃ j ∈ r, R i j)
    (inj : ∀ i ∈ l, ∀ k ∈ l, ∀ j, R i j → R k j → i = k) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨b,hb,h⟩ := lift a (by simp)
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hl
    have hi : ∀ i ∈ l, i ∈ a :: l := fun _ h => List.mem_cons_of_mem _ h
    have lift' : ∀ i ∈ l, ∃ j ∈ r.erase b, R i j := by
      intro i hx
      obtain ⟨j,hj,hy⟩ := lift i (hi i hx)
      have hne : j ≠ b := by
        intro e
        subst j
        have := inj i (hi i hx) a (by simp) b hy h
        exact ha (this ▸ hx)
      exact ⟨j, (List.mem_erase_of_ne hne).mpr hj, hy⟩
    have he := ih (r.erase b) hl lift' (fun i x k y => inj i (hi _ x) k (hi _ y))
    rw [List.length_erase_of_mem hb] at he
    have := List.length_pos_of_mem hb
    rw [List.length_cons]; omega

private theorem sum_bounds (l : List A) (f : A → Nat) (k : Nat)
    (hf : ∀ i ∈ l, k ≤ f i) : l.length*k ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,Nat.add_comm]
    exact Nat.add_le_add (hf a (by simp)) (ih fun i h => hf i (List.mem_cons_of_mem _ h))

private theorem sum_add (l : List A) (f g : A → Nat) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem count (l : List A) (p : A → Prop) :
    (keep l p).length = (l.map fun a => if p a then 1 else 0).sum := by
  unfold keep
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h,ih,Nat.add_comm]

private theorem swap_sum (l : List A) (r : List B) (h : A → B → Prop) :
    (l.map fun x => (keep r (h x)).length).sum =
      (r.map fun y => (keep l (fun x => h x y)).length).sum := by
  induction l with
  | nil => simp [keep]; induction r with
    | nil => rfl
    | cons y r ih => rw [List.map_cons,List.sum_cons,←ih,Nat.zero_add]
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih,count r]
    have he : ∀ y, (keep (a::l) (fun x=> h x y)).length =
        (if h a y then 1 else 0) + (keep l (fun x=> h x y)).length := by
      intro y
      by_cases ht : h a y <;> simp [keep,ht,Nat.add_comm]
    simp only [he, sum_add]

private theorem split (r : List I) (p : I → Prop) :
    (keep r fun i => ¬p i).length + (keep r p).length = r.length := by
  simpa [keep,Nat.add_comm] using
    (List.filter_append_perm (fun i => decide (p i)) r).length_eq

def degree (c : I → Eight A) (rows : List I) (x : A) : Nat :=
  (keep rows fun i => x ∈ slots (c i)).length

def Covers (c : I → Eight A) (l : List A) (rows : List I) : Prop :=
  ∀ i ∈ rows, ∀ a ∈ slots (c i), a ∈ l

def Unique (c : I → Eight A) (rows : List I) : Prop :=
  ∀ i ∈ rows, ∀ j ∈ rows, ∀ z, z ∈ pairs (c i) → z ∈ pairs (c j) → i=j

/-- Peel all labels of degree below the fixed threshold. -/
theorem peel (c : I → Eight A) (k : Nat)
    (l : List A) (r : List I) (hl : l.Nodup) (hr : r.Nodup)
    (hcover : Covers c l r) :
    ∃ L : List A, ∃ R : List I,
      L.Nodup ∧ R.Nodup ∧ (∀ i ∈ R, i ∈ r) ∧ L.length ≤ l.length ∧
      r.length ≤ R.length + l.length*k ∧ Covers c L R ∧
      ∀ a ∈ L, k ≤ degree c R a := by
  by_cases h : ∃ a ∈ l, degree c r a < k
  · obtain ⟨a,ha,hd⟩ := h
    let t := keep r fun i => a ∉ slots (c i)
    have ht : t.Sublist r := List.filter_sublist
    have hh : Covers c (l.erase a) t := by
      intro i hi x hx
      have hn := (kept.mp hi).2
      have e : x ≠ a := fun eq => hn (eq ▸ hx)
      exact (List.mem_erase_of_ne e).mpr (hcover i (ht.subset hi) _ hx)
    have he : t.length + degree c r a = r.length := by
      exact split r (fun i => a ∈ slots (c i))
    have hae : (l.erase a).length + 1 = l.length := by
      rw [List.length_erase_of_mem ha]
      have := List.length_pos_of_mem ha
      omega
    obtain ⟨L,R,hL,hR,hs,hL',hR',hz⟩ :=
      peel c k (l.erase a) t (hl.erase a) (hr.sublist ht) hh
    refine ⟨L,R,hL,hR,fun i hi => ht.subset (hs i hi),by omega,?_,hz⟩
    rw [←hae,Nat.succ_mul]
    omega
  · exact ⟨l,r,hl,hr,fun _ hm=>hm,Nat.le_refl _,by omega,hcover,
      fun a ha => Nat.le_of_not_lt fun he => h ⟨a,ha,he⟩⟩
termination_by l.length
decreasing_by omega

def high (l : List A) (r : Rat) (f : A → Rat) : List A :=
  keep l fun a => ¬ Small r (f a)

/-- The exact repair-free count needed for iteration. -/
private theorem grow {l : List A} {r : List I} {c : I → Eight A}
    (hl : l.Nodup) (hr : r.Nodup) (hc : Covers c l r) (hu : Unique c r)
    {D : Nat} (hd : ∀ a ∈ l, 8*D ≤ degree c r a)
    {f : A → Rat} (hf : ∀ i ∈ r, Flow (c i) f)
    {q : Rat} (hq : 0 < q) :
    (high l q f).length * D ≤ (high l q (fun a => 3*f a)).length ^ 2 := by
  let U := high l q f
  let V := high l q fun a => 3*f a
  have ul : U.Sublist l := List.filter_sublist
  let meets := fun i => ∃ a ∈ U, a ∈ slots (c i)
  have he : U.length * (8*D) ≤
      (r.map fun i => (keep U (fun x => x ∈ slots (c i))).length).sum := by
    rw [← swap_sum U r (fun x i => x ∈ slots (c i))]
    exact sum_bounds U (degree c r) _ (fun a h => hd a (ul.subset h))
  have count₁ : ∀ s : List I,
      (s.map fun i => (keep U (fun x => x ∈ slots (c i))).length).sum ≤
      8 * (keep s meets).length := by
    intro s
    induction s with
    | nil => simp [keep]
    | cons i s ih =>
      rw [List.map_cons,List.sum_cons]
      by_cases h : meets i
      · have h₁ : (keep U fun x => x ∈ slots (c i)).length ≤ (slots (c i)).length := by
          apply disjoint_charge _ _ Eq ((hl.sublist ul).sublist List.filter_sublist)
          · exact fun x hx => ⟨x,(kept.mp hx).2,rfl⟩
          · exact fun _ _ _ _ _ e e' => e.trans e'.symm
        rw [slots_length] at h₁
        have h₂ : keep (i::s) meets = i :: keep s meets := by simp [keep,h]
        rw [h₂, List.length_cons]
        omega
      · have h₁ : (keep U fun x => x ∈ slots (c i)).length = 0 := by
          apply Nat.eq_zero_of_not_pos
          intro hy
          let L := keep U fun x => x ∈ slots (c i)
          have hh := L.get_mem ⟨0,hy⟩
          exact h ⟨_,kept.mp hh⟩
        have h₂ : keep (i::s) meets = keep s meets := by simp [keep,h]
        rw [h₂,h₁,Nat.zero_add]
        exact ih
  have count₂ : (keep r meets).length ≤ (cart V V).length := by
    apply disjoint_charge _ _ (fun i z => z ∈ pairs (c i))
      (hr.sublist List.filter_sublist)
    · intro i hi
      obtain ⟨hir,a,ha,hx⟩ := kept.mp hi
      obtain ⟨⟨z,z'⟩,hz,hz₁,hz₂⟩ := spread (hf _ hir) hq hx (kept.mp ha).2
      have hm := pairs_mem hz
      exact ⟨(z,z'), (cart_mem _ _ _ _).mpr
        ⟨kept.mpr ⟨hc _ hir _ hm.1,hz₁⟩, kept.mpr ⟨hc _ hir _ hm.2,hz₂⟩⟩,hz⟩
    · exact fun i hi j hj => hu i (kept.mp hi).1 j (kept.mp hj).1
  rw [cart_length] at count₂
  have h := Nat.le_trans he (count₁ r)
  rw [Nat.mul_left_comm] at h
  rw [Nat.pow_two]
  exact Nat.le_trans (Nat.le_of_mul_le_mul_left h (by decide)) count₂

def amplify (k : Nat) (f : A → Rat) := fun a => ((3^k : Nat) : Rat) * f a

private theorem amp_flow (k : Nat) {f : A → Rat} {c : Eight A} (h : Flow c f) :
    Flow c (amplify k f) := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  simp only [Flow,amplify] at *
  grind

private theorem many_pow {l : List A} {r : List I} {c : I → Eight A}
    (hl : l.Nodup) (hr : r.Nodup) (hc : Covers c l r) (hu : Unique c r)
    {f : A → Rat} (hf : ∀ i ∈ r, Flow (c i) f)
    {q : Rat} (hq : 0 < q) (hm : ∃ i ∈ l, ¬Small q (f i))
    (k d : Nat) (hd : ∀ a ∈ l, 8*d ≤ degree c r a) :
    d^(2^k-1) ≤ (high l q (amplify k f)).length^(2^k) := by
  induction k with
  | zero =>
    obtain ⟨i,hi,ht⟩ := hm
    rw [Nat.pow_zero,Nat.pow_one]
    apply List.length_pos_of_mem (a := i)
    apply kept.mpr
    refine ⟨hi,?_⟩
    change ¬Small q (((3^0 : Nat):Rat)*f i)
    rw [show ((3^0:Nat):Rat) = 1 by decide, Rat.one_mul]
    exact ht
  | succ k ih =>
    have hs := grow hl hr hc hu hd (fun i h => amp_flow k (hf i h)) hq
    have heq : (fun a => 3 * amplify k f a) = amplify (k+1) f := by
      funext a
      unfold amplify
      rw [Nat.pow_succ, Rat.natCast_mul, show ((3:Nat):Rat) = 3 by decide]
      grind
    rw [heq] at hs
    have ar : 2^(k+1)-1 = (2^k-1)+2^k := by
      rw [Nat.pow_succ]; have := Nat.one_le_pow k 2 (by decide); omega
    rw [ar,Nat.pow_add,Nat.pow_succ 2 k,Nat.mul_comm _ 2,Nat.pow_mul]
    apply Nat.le_trans (Nat.mul_le_mul_right (d^(2^k)) ih)
    rw [←Nat.mul_pow]
    exact Nat.pow_le_pow_left hs _

private theorem many {l : List A} {r : List I} {c : I → Eight A}
    (hl : l.Nodup) (hr : r.Nodup) (hc : Covers c l r) (hu : Unique c r)
    {f : A → Rat} (hf : ∀ i ∈ r, Flow (c i) f)
    {q : Rat} (hq : 0 < q) (hm : ∃ i ∈ l, ¬Small q (f i))
    (k d : Nat) (hd : ∀ a ∈ l, 8*(2*d) ≤ degree c r a)
    (base : 2*d ≤ 2^(2^k)) :
    d ≤ (high l q (amplify k f)).length := by
  have hr' := many_pow hl hr hc hu hf hq hm k (2*d) hd
  have hq' : 0 < 2^k := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_left (c:=2) _ (by decide)
  apply (Nat.pow_le_pow_iff_left (n:=2^k) (by omega)).mp
  rw [Nat.mul_pow 2 (high _ _ _).length]
  have h := Nat.mul_le_mul base hr'
  rw [Nat.mul_comm (2*d), ←Nat.pow_succ,
    show Nat.succ (2^k-1) = 2^k by omega] at h
  exact h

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
    (hl : l.Nodup) (hr : r.Nodup) (hc : Covers c l r) (hu : Unique c r)
    {f : A → Rat} (hf : ∀ i ∈ r, Flow (c i) f)
    {k d : Nat} (hd : ∀ a ∈ l, 8*(2*d) ≤ degree c r a) (base : 2*d ≤ 2^(2^k))
    (a : A) (ha : a ∈ l) :
    ((d : Nat):Rat) * (f a * f a) ≤ ((3^k * 3^k : Nat):Rat) * dot l f f := by
  let D := ((3^k * 3^k : Nat):Rat)
  by_cases he : f a = 0
  · rw [he,Rat.zero_mul,Rat.mul_zero]
    exact Rat.mul_nonneg Rat.natCast_nonneg (nonneg l (fun _ _ => square _))
  let q := if 0 < f a then f a else -f a
  have ht : 0 < q ∧ ¬Small q (f a) ∧ f a*f a = q*q := by
    unfold q Small
    split <;> grind
  let U := high l q (amplify k f)
  have hU : d ≤ U.length := many hl hr hc hu hf ht.1 ⟨a,ha,ht.2.1⟩ k d hd base
  have lower := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hU) (square (f a))
  rw [←const_sum] at lower
  let g := fun z => D * (f z*f z)
  have hg : ∀ z ∈ U, f a*f a ≤ g z := by
    intro z hz
    have hm : ¬Small q (amplify k f z) := (kept.mp hz).2
    rw [ht.2.2]
    apply Rat.le_trans (sq_lower _ _ ht.1 hm)
    unfold amplify g D
    rw [Rat.natCast_mul]
    grind
  rw [dot,←times]
  exact Rat.le_trans (Rat.le_trans lower (mono U hg))
    (sum_keep _ _ g (fun z => Rat.mul_nonneg Rat.natCast_nonneg (square _)))

/-- Tensoring the scalar estimate does not require a tensor basis.
    Just apply it down a column and along each resulting row. -/
private theorem double {l : List A} {r : List I} {c : I → Eight A}
    (hl : l.Nodup) (hr : r.Nodup) (hc : Covers c l r) (hu : Unique c r)
    {M : A × A → Rat} (hf : ∀ i ∈ r, Tensor (c i) M)
    {k d : Nat} (hd : ∀ a ∈ l, 8*(2*d) ≤ degree c r a) (base : 2*d ≤ 2^(2^k))
    (z : A × A) (hz : z ∈ cart l l) :
    ((d * d : Nat):Rat) * (M z * M z) ≤
      (((3^k * 3^k) * (3^k * 3^k) : Nat):Rat) * dot (cart l l) M M := by
  rcases z with ⟨x,y⟩
  have ⟨hx,hy⟩ := (cart_mem _ _ _ _).mp hz
  let D := ((d : Nat):Rat)
  let C := ((3^k * 3^k : Nat):Rat)
  have h₁ := scalar hl hr hc hu (f:=fun u => M (u,y))
    (fun i hi => (hf i hi y).1) hd base x hx
  have h₂ : D * dot l (fun u => M (u,y)) (fun u => M (u,y)) ≤ C * dot (cart l l) M M := by
    rw [dot,dot,cart_sum,←times,←times]
    apply mono
    intro u _
    exact scalar hl hr hc hu (f:=fun v => M (u,v)) (fun i hi => (hf i hi u).2) hd base y hy
  have hD : 0 ≤ D := Rat.natCast_nonneg
  have hC : 0 ≤ C := Rat.natCast_nonneg
  rw [Rat.natCast_mul, Rat.natCast_mul (3^k * 3^k),Rat.mul_assoc, Rat.mul_assoc]
  have h₃ := Rat.mul_le_mul_of_nonneg_left h₁ hD
  rw [←Rat.mul_assoc D C,Rat.mul_comm D C,Rat.mul_assoc C D] at h₃
  exact Rat.le_trans h₃ (Rat.mul_le_mul_of_nonneg_left h₂ hC)

/-- The private rows of a minimum-degree core obey this estimate.
    We only need equal row/column sums in both arguments separately,
    so orthogonal projection need not preserve any pointwise signs. -/
theorem core_bound {l : List A} {r : List I} {c : I → Eight A}
    (hl : l.Nodup) (hr : r.Nodup) (hc : Covers c l r) (hu : Unique c r)
    {V : I → A × A → Rat} (hf : ∀ i ∈ r, ∀ j ∈ r, Tensor (c j) (V i))
    (hp : Minor r V (fun i => key (c i)))
    {k d : Nat} (hd : ∀ a ∈ l, 8*(2*d) ≤ degree c r a) (base : 2*d ≤ 2^(2^k)) :
    (d * d) * r.length ≤
      (l.length*l.length) * ((3^k*3^k)*(3^k*3^k)) := by
  let W := fun F => ∀ j ∈ r, Tensor (c j) F
  have hw : Closed W :=
    ⟨fun _ _ => (closed_tensor _).1,fun f g b u v j h =>
      (closed_tensor _).2 f g b (u j h) (v j h)⟩
  have ht : ∀ i ∈ r, key (c i) ∈ cart l l := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := key_mem (c i)
    exact (cart_mem _ _ _ _).mpr ⟨hc i hi _ h₁,hc i hi _ h₂⟩
  rw [←cart_length]
  exact leverage hw _ _ r hr V hf hp ht _ _ (fun _ h => double hl hr hc hu h hd base)

end
end P1.Spread
