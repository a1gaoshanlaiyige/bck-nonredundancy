import Witnesses

/-!
# A finite upper bound with complete links

The theorem complete_upper concerns the complete-link model in §5 of
*Two parabolas for the punctured identity*. Each used side has its own
bit, the four side classes are disjoint, and at each corner any pair of
incident sides in different directions completes uniquely. Vertices need
not be separate from side bits, so the usual separate-name model is a
special case. The bound is 4 (4t−n)₊⁴ ≤ n⁵
for t squares and n available bits. No growth hypothesis is needed.

All weights below are natural numbers. A common denominator clears the
three reciprocal sums, and the fourth-power inequality follows from one
pointwise application of arithmetic-geometric mean.
-/

namespace P1.Complete
noncomputable section
open Classical

variable {U V : Type}

private def sum : List U → (U → Nat) → Nat
  | [], _ => 0
  | a :: l, f => f a + sum l f

private theorem const_sum (l : List U) (k : Nat) :
    sum l (fun _ => k) = l.length*k := by
  induction l with
  | nil => simp [sum]
  | cons x l ih => simp only [sum, ih, List.length_cons, Nat.succ_mul]; omega

private theorem plus (l : List U) (f g : U → Nat) :
    sum l (fun x => f x + g x) = sum l f + sum l g := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [sum, ih]; omega

private theorem times (l : List U) (k : Nat) (f : U → Nat) :
    sum l (fun x => k * f x) = k * sum l f := by
  induction l with
  | nil => simp [sum]
  | cons x l ih => simp only [sum, ih, Nat.mul_add]

private theorem timesR (l : List U) (f : U → Nat) (k : Nat) :
    sum l (fun x => f x * k) = sum l f * k := by
  induction l with
  | nil => simp [sum]
  | cons x l ih => simp only [sum, ih, Nat.add_mul]

private theorem mono (l : List U) {f g : U → Nat} (h : ∀ i, f i ≤ g i) :
    sum l f ≤ sum l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih => exact Nat.add_le_add (h x) ih

private theorem point_le (l : List U) (f : U → Nat) {x : U} (hx : x ∈ l) :
    f x ≤ sum l f := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with h | h
    · rw [h, sum]; omega
    · rw [sum]; have := ih h; omega

private theorem fubini (l : List U) (r : List V) (f : U → V → Nat) :
    sum l (fun x => sum r (f x)) = sum r (fun y => sum l (fun x => f x y)) := by
  induction l with
  | nil => simp [sum, const_sum]
  | cons a l ih => simp only [sum, ih, plus]

private def cart (l : List U) (r : List V) := l.flatMap fun x => r.map fun y => (x,y)

private theorem map_sum (l : List U) (f : U → V) (g : V → Nat) :
    sum (l.map f) g = sum l (fun x => g (f x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, sum, ih]

private theorem append_sum (l r : List U) (f : U → Nat) :
    sum (l ++ r) f = sum l f + sum r f := by
  induction l with
  | nil => simp [sum]
  | cons x l ih => simp only [List.cons_append, sum, ih, Nat.add_assoc]

private theorem cart_sum (l : List U) (r : List V) (f : U × V → Nat) :
    sum (cart l r) f = sum l (fun x => sum r (fun y => f (x,y))) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change sum (r.map (fun y => (x,y)) ++ cart l r) f = _
    rw [append_sum, map_sum, ih, sum]

private def bit (P : Prop) : Nat := if P then 1 else 0

private theorem bit_on {P : Prop} (h : P) : bit P = 1 := if_pos h
private theorem bit_off {P : Prop} (h : ¬P) : bit P = 0 := if_neg h

private theorem bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  by_cases h : p <;> simp [bit, h]

private def Once (l : List U) := ∀ x, sum l (fun y => bit (y=x)) = 1

private theorem fin_once (n : Nat) : Once (List.finRange n) := by
  induction n with
  | zero => intro x; exact Fin.elim0 x
  | succ n ih =>
    intro x
    rw [List.finRange_succ, sum, map_sum]
    induction x using Fin.cases with
    | zero => simp [bit, Fin.succ_ne_zero, const_sum]
    | succ y =>
      simp only [Fin.succ_inj]
      have h : (0 : Fin (n+1)) ≠ y.succ := Ne.symm (Fin.succ_ne_zero y)
      rw [bit_off h, Nat.zero_add]
      exact ih y

private theorem cart_once {l : List U} {r : List V} (hl : Once l) (hr : Once r) :
    Once (cart l r) := by
  rintro ⟨x,y⟩
  rw [cart_sum]
  simp only [Prod.mk.injEq, bit_and, times, hr _, Nat.mul_one, hl _]

/-- Sum an indicator over the codomain first. This is the only general
    counting principle needed for the weighted path injection. -/
private theorem inject_count {l : List U} {r : List V} (hl : Once l) (hr : Once r)
    (P : U → Prop) (Q : V → Prop) (f : U → V)
    (maps : ∀ x, P x → Q (f x))
    (inj : ∀ x y, P x → P y → f x = f y → x = y) :
    sum l (fun x => bit (P x)) ≤ sum r (fun y => bit (Q y)) := by
  let w := fun x y => bit (P x) * bit (y=f x)
  have hrow : (fun x => sum r (w x)) = fun x => bit (P x) := by
    funext x
    simp only [w, times, hr _, Nat.mul_one]
  rw [←hrow, fubini]
  apply mono
  intro y
  by_cases he : ∃ x, P x ∧ y = f x
  · obtain ⟨x,hx,rfl⟩ := he
    rw [bit_on (maps x hx), ←hl x]
    apply mono
    intro z
    by_cases hz : P z
    · by_cases hf : f x = f z
      · have h := inj z x hz hx hf.symm
        rw [show w z (f x) = 1 by simp [w, bit, hz, hf], bit_on h]
        exact Nat.le_refl _
      · simp [w, bit, hf]
    · simp [w, bit, hz]
  · have hh : (fun x => w x y) = fun _ => 0 := by
      funext x
      by_cases hx : P x
      · have hy : y ≠ f x := fun e => he ⟨x,hx,e⟩
        simp [w, bit, hy]
      · simp [w, bit, hx]
    rw [hh, const_sum]
    omega

/-! ## Natural-number Hölder inequality -/

private theorem eq_of_totals {l : List U} {f g : U → Nat}
    (hle : ∀ x ∈ l, f x ≤ g x) (he : sum l f = sum l g) :
    ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hx := hle a (by simp)
    have hr : ∀ x ∈ l, f x ≤ g x := fun x h => hle x (List.mem_cons_of_mem _ h)
    have ht : sum l f ≤ sum l g := by
      clear ih hle he
      induction l with
      | nil => exact Nat.le_refl _
      | cons b l ih =>
        exact Nat.add_le_add (hr _ (by simp)) (ih (fun x h => hr x (List.mem_cons_of_mem _ h)))
    rw [sum, sum] at he
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · exact ih hr (by omega) x h

private theorem positive_point {l : List U} {f : U → Nat} (hp : 0 < sum l f) :
    ∃ x ∈ l, 0 < f x := by
  induction l with
  | nil => simp [sum] at hp
  | cons a l ih =>
    by_cases ha : 0 < f a
    · exact ⟨a,by simp,ha⟩
    rw [sum] at hp
    obtain ⟨x,hx,h⟩ := ih (by omega)
    exact ⟨x,List.mem_cons_of_mem _ hx,h⟩

private theorem pick {l : List U} {f : U → Nat} (hp : 0 < sum l f) (g : U → Nat) :
    ∃ x ∈ l, 0 < f x ∧ sum l f * g x ≤ sum l g * f x := by
  apply Classical.byContradiction
  intro h
  have hle : ∀ x ∈ l, sum l g * f x ≤ sum l f * g x := by
    intro x hx
    by_cases ht : sum l f * g x ≤ sum l g * f x
    · by_cases hh : 0 < f x
      · exact (h ⟨x,hx,hh,ht⟩).elim
      · rw [show f x=0 by omega, Nat.mul_zero]; omega
    · omega
  have he := eq_of_totals (f := fun x => sum l g*f x) (g := fun x => sum l f*g x)
    hle (by rw [times, times, Nat.mul_comm])
  obtain ⟨x,hx,hp'⟩ := positive_point hp
  exact h ⟨x,hx,hp',Nat.le_of_eq (he x hx).symm⟩

private theorem two_ag (a b : Nat) : 4*(a*b) ≤ (a+b)^2 := by
  rcases Nat.le_total a b with h | h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_comm d a]
    omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_comm d b]
    omega

private theorem four_ag (a b c d : Nat) : 4^4*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  have h := Nat.mul_le_mul (two_ag a b) (two_ag c d)
  have g := Nat.pow_le_pow_left (two_ag (a+b) (c+d)) 2
  calc
    _ = 4^2 * ((4*(a*b)) * (4*(c*d))) := by
      change (4*4*4*4)*(a*b*c*d) = (4*4) * _
      ac_rfl
    _ ≤ 4^2 * ((a+b)^2 * (c+d)^2) := Nat.mul_le_mul_left _ h
    _ = (4*((a+b)*(c+d)))^2 := by rw [Nat.mul_pow, Nat.mul_pow (a+b)]
    _ ≤ ((a+b+(c+d))^2)^2 := g
    _ = (a+b+c+d)^4 := by rw [←Nat.add_assoc, ←Nat.pow_mul]

private theorem scalar_bound (a b c d A B C D u s : Nat)
    (hb : b ≤ B) (hc : c ≤ C) (hd : d ≤ D) (hu : 0 < u)
    (h : u^4 ≤ a*b*c*d)
    (hg : s*(a*B*C*D + A*b*C*D + A*B*c*D + A*B*C*d) ≤ (4*(A*B*C*D))*u) :
    s^4 ≤ A*B*C*D := by
  let W := a*B*C*D + A*b*C*D + A*B*c*D + A*B*C*d
  have hw : 0 < W := by
    have hv : 0 < a*b*c*d := Nat.lt_of_lt_of_le (Nat.pow_pos hu) h
    exact Nat.lt_of_lt_of_le hv (Nat.le_trans (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left a hb) hc) hd) (by unfold W; omega))
  have hh : 4^4*((a*b*c*d)*(A*B*C*D)^3) ≤ W^4 := by
    apply Nat.le_trans _ (four_ag (a*B*C*D) (A*b*C*D) (A*B*c*D) (A*B*C*d))
    apply Nat.le_of_eq
    rw [show (A*B*C*D)^3=(A*B*C*D)*(A*B*C*D)*(A*B*C*D) by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]]
    ac_rfl
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := 4) hw)
  calc
    s^4 * W^4 = (s*W)^4 := (Nat.mul_pow _ _ _).symm
    _ ≤ (4*(A*B*C*D)*u)^4 := Nat.pow_le_pow_left hg 4
    _ = (A*B*C*D)*(4^4*(u^4*(A*B*C*D)^3)) := by
      rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_succ (A*B*C*D) 3]
      ac_rfl
    _ ≤ (A*B*C*D)*(4^4*((a*b*c*d)*(A*B*C*D)^3)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))
    _ ≤ (A*B*C*D)*W^4 := Nat.mul_le_mul_left _ hh

private theorem holder (l : List U) (a b c d u : U → Nat)
    (h : ∀ x, u x ^ 4 ≤ a x * b x * c x * d x) :
    (sum l u)^4 ≤ sum l a * sum l b * sum l c * sum l d := by
  by_cases hp : 0 < sum l u
  · let A := sum l a
    let B := sum l b
    let C := sum l c
    let D := sum l d
    let w := fun x => a x*B*C*D + A*b x*C*D + A*B*c x*D + A*B*C*d x
    have hw : sum l w = 4*(A*B*C*D) := by
      simp only [w, plus, times, timesR]
      unfold A B C D
      omega
    obtain ⟨x,hx,hp',he⟩ := pick hp w
    rw [hw] at he
    exact scalar_bound (a x) _ _ _ (sum l a) _ _ _ _ _ (point_le l b hx)
      (point_le l c hx) (point_le l d hx) hp' (h x) he
  · rw [show sum l u = 0 by omega]
    exact Nat.zero_le _

/-! ## Square systems and the three-step injection -/

variable {t n : Nat}
abbrev Slot (n t : Nat) := Fin t → Fin n

/-- At a corner z, a z-a side and a z-b side have a unique completion.
    Requiring this at each of the four vertex classes is essential. -/
structure Corner (z a b : Slot n t) : Prop where
  fill : ∀ i j, z i = z j → ∃ k, z k = z i ∧ a k = a i ∧ b k = b j
  unique : ∀ i j, z i = z j → a i = a j → b i = b j → i = j

theorem Corner.flip {z a b : Slot n t} (h : Corner z a b) : Corner z b a := by
  constructor
  · intro i j e
    obtain ⟨k,hk,ha,hb⟩ := h.fill j i e.symm
    exact ⟨k,hk.trans e.symm,hb,ha⟩
  · exact fun i j hz hb ha => h.unique i j hz ha hb

/-- Side names agree exactly when the two endpoints agree. -/
def Side (e z w : Slot n t) := ∀ i j, e i = e j ↔ z i = z j ∧ w i = w j

/-- Four distinct side classes. Within a class the Side law is used. -/
def Separate (xa ay yb xb : Slot n t) :=
  ∀ i j, xa i ≠ ay j ∧ xa i ≠ yb j ∧ xa i ≠ xb j ∧
    ay i ≠ yb j ∧ ay i ≠ xb j ∧ yb i ≠ xb j

/-- This is the exact original list of eight-tuples with private
    witnesses, not a numerical assumption on the path count. -/
def Private (x a y b xa ay yb xb : Slot n t) : Prop :=
  ∀ i, ∃ σ : Fin n → Bool, ∀ c,
    let z := evaluate σ (x c,a c,xa c,b c,y c,yb c,xb c,ay c)
    (c = i → z = target) ∧ (c ≠ i → P z)

private def Hits (x a y b : Slot n t) : Prop :=
  ∀ i, ∃ σ : Fin n → Bool, σ (x i) = true ∧ σ (y i) = true ∧
    ∀ c, (σ (x c) = true → σ (y c) = true → c = i) ∧
      ((σ (x c) = true ∨ σ (y c) = true) → σ (a c) = false ∧ σ (b c) = false) ∧
      (σ (x c) = true ∨ σ (y c) = true ∨ σ (a c) = true ∨ σ (b c) = true)

set_option synthInstance.maxSize 1024 in
local instance wordDec : DecidableEq Word := inferInstance

private theorem support : ∀ x a s b y u w v : Bool,
    let z : Word := (x,a,s,b,y,u,w,v)
    Q z →
      ((x = true ∧ y = true) ↔ z = target) ∧
      ((x = true ∨ y = true) → a = false ∧ b = false) ∧
      (x = true ∨ y = true ∨ a = true ∨ b = true) := by decide

private theorem hits {x a y b xa ay yb xb : Slot n t}
    (hw : Private x a y b xa ay yb xb) : Hits x a y b := by
  intro i
  obtain ⟨σ,hσ⟩ := hw i
  have hi := (hσ i).1 rfl
  have hh := support (σ (x i)) (σ (a i)) (σ (xa i)) (σ (b i))
    (σ (y i)) (σ (yb i)) (σ (xb i)) (σ (ay i)) (Or.inl hi)
  have he := hh.1.mpr hi
  refine ⟨σ,he.1,he.2,?_⟩
  intro c
  have hc := hσ c
  have hq : Q (evaluate σ (x c,a c,xa c,b c,y c,yb c,xb c,ay c)) := by
    by_cases h : c = i
    · exact Or.inl (hc.1 h)
    · exact Or.inr (hc.2 h)
  have ht := support (σ (x c)) (σ (a c)) (σ (xa c)) (σ (b c))
    (σ (y c)) (σ (yb c)) (σ (xb c)) (σ (ay c)) hq
  refine ⟨?_,ht.2⟩
  intro hx hy
  by_cases h : c = i
  · exact h
  · have hu := hc.2 h
    change P (σ (x c), σ (a c), σ (xa c), σ (b c), σ (y c), σ (yb c), σ (xb c), σ (ay c)) at hu
    rw [ht.1.mp ⟨hx,hy⟩] at hu
    exact (target_bad hu).elim

private theorem Hits.xy {x a y b : Slot n t} (h : Hits x a y b) : Hits y a x b := by
  intro i
  obtain ⟨σ,hx,hy,hs⟩ := h i
  refine ⟨σ,hy,hx,?_⟩
  intro c
  obtain ⟨u,v,w⟩ := hs c
  exact ⟨fun hy' hx' => u hx' hy', fun e => v e.symm, by grind⟩

private theorem Hits.ab {x a y b : Slot n t} (h : Hits x a y b) : Hits x b y a := by
  intro i
  obtain ⟨σ,hx,hy,hs⟩ := h i
  refine ⟨σ,hx,hy,?_⟩
  intro c
  obtain ⟨u,v,w⟩ := hs c
  exact ⟨u,fun e => (v e).symm,by grind⟩

/-- The endpoint pair of A(j) - X(i) - A(i) - Y(i) determines i.
    The j-side is completed over the same B corner as i. -/
private theorem path_inj {x a y b : Slot n t} (ha : Corner a x y) (h : Hits x a y b)
    {i j i' j' : Fin t} (hx : x j = x i) (hne : a j ≠ a i)
    (hx' : x j' = x i') (hb' : b j' = b i')
    (he : a j = a j') (hy : y i = y i') : i = i' := by
  obtain ⟨σ,hsx,hsy,hw⟩ := h i
  by_cases hi : i' = i
  · exact hi.symm
  have hsj : σ (x j) = true := by rw [hx,hsx]
  have hsi : σ (y i') = true := by rw [←hy,hsy]
  have hx0 : σ (x j') ≠ true := fun ht => hi ((hw i').1 (hx' ▸ ht) hsi)
  have ha0 : σ (a j') = false := by rw [←he]; exact ((hw j).2.1 (Or.inl hsj)).1
  have hb0 : σ (b j') = false := by rw [hb']; exact ((hw i').2.1 (Or.inr hsi)).2
  have hy1 : σ (y j') = true := by
    have := (hw j').2.2
    grind
  obtain ⟨c,hac,hxc,hyc⟩ := ha.fill j j' he
  have hc := (hw c).1 (hxc.symm ▸ hsj) (hyc.symm ▸ hy1)
  exact (hne (hac.symm.trans (congrArg a hc))).elim


/-! ## Count paths, decorating each endpoint with a free side -/

private def used (e : Slot n t) (z : Fin n) := ∃ i, e i = z

/-- Number of distinct side names occurring in e. -/
def size (e : Slot n t) := sum (List.finRange n) (fun z => bit (used e z))

private def deg (e : Slot n t) (i : Fin t) :=
  sum (List.finRange t) (fun j => bit (e j=e i))

private def weight (xa ay xb : Slot n t) (i : Fin t) :=
  (deg xb i - 1) * (deg xa i * deg ay i)

private def merge {x a b : Slot n t} (hx : Corner x a b) (j k : Fin t) : Fin t :=
  if h : x j = x k then Classical.choose (hx.fill j k h) else j

private theorem merge_spec {x a b : Slot n t} (hx : Corner x a b) (j k : Fin t)
    (e : x j = x k) :
    x (merge hx j k) = x j ∧ a (merge hx j k) = a j ∧ b (merge hx j k) = b k := by
  unfold merge
  rw [dif_pos e]
  exact Classical.choose_spec (hx.fill j k e)

private def other (e : Slot n t) (i j : Fin t) : Prop := e j = e i ∧ j ≠ i

private theorem other_sum (e : Slot n t) (i : Fin t) :
    sum (List.finRange t) (fun j => bit (other e i j)) = deg e i - 1 := by
  have hh : (fun j => bit (e j=e i)) =
      fun j => bit (other e i j) + bit (j=i) := by
    funext j
    by_cases h : j=i <;> simp [bit, other, h]
  unfold deg
  rw [hh,plus,fin_once t i]
  omega

/-- The decorated path starts at A(j), passes through X(i), A(i),
    and ends at Y(i). The endpoints have free sides indexed by k, l.
    Merging j and k transports the first decoration to its endpoint. -/
private theorem decorated {x a y b xa ay yb xb : Slot n t}
    (hx : Corner x a b) (ha : Corner a x y) (hy : Corner y a b)
    (h : Hits x a y b)
    (sx : Side xa x a) (sy : Side ay y a) (sb : Side yb y b) (su : Side xb x b)
    {i j k l i' j' k' l' : Fin t}
    (p : other xb i j ∧ xa k = xa i ∧ ay l = ay i)
    (q : other xb i' j' ∧ xa k' = xa i' ∧ ay l' = ay i')
    (e : (ay (merge hx j k), yb l) = (ay (merge hx j' k'), yb l')) :
    (i,j,k,l) = (i',j',k',l') := by
  obtain ⟨⟨hj,hn⟩,hk,hl⟩ := p
  obtain ⟨⟨hj',_⟩,hk',hl'⟩ := q
  obtain ⟨xj,bj⟩ := (su _ _).mp hj
  obtain ⟨xk,ak⟩ := (sx _ _).mp hk
  obtain ⟨yl,al⟩ := (sy _ _).mp hl
  obtain ⟨xj',bj'⟩ := (su _ _).mp hj'
  obtain ⟨xk',ak'⟩ := (sx _ _).mp hk'
  obtain ⟨yl',al'⟩ := (sy _ _).mp hl'
  obtain ⟨xm,am,bm⟩ := merge_spec hx j k (xj.trans xk.symm)
  obtain ⟨xm',am',bm'⟩ := merge_spec hx j' k' (xj'.trans xk'.symm)
  obtain ⟨ym',ae⟩ := (sy _ _).mp (congrArg Prod.fst e)
  obtain ⟨ye,be⟩ := (sb _ _).mp (congrArg Prod.snd e)
  have he : a j = a j' := am.symm.trans (ae.trans am')
  have hi := path_inj ha h xj (fun haj => hn (hx.unique j i xj haj bj))
    xj' bj' he (yl.symm.trans (ye.trans yl'))
  have hjj := hx.unique j j' (by rw [xj,xj',hi]) he (by rw [bj,bj',hi])
  have hmm := ha.unique _ _ ae (by rw [xm,xm',hjj]) ym'
  have hkk := hx.unique k k' (by rw [xk,xk',hi]) (by rw [ak,ak',hi])
    (bm.symm.trans ((congrArg b hmm).trans bm'))
  have hll := hy.unique l l' ye (by rw [al,al',hi]) be
  rw [hi,hjj,hkk,hll]

private theorem path_bound {x a y b xa ay yb xb : Slot n t}
    (hx : Corner x a b) (ha : Corner a x y) (hy : Corner y a b)
    (h : Hits x a y b)
    (sx : Side xa x a) (sy : Side ay y a) (sb : Side yb y b) (su : Side xb x b) :
    sum (List.finRange t) (weight xa ay xb) ≤ size ay * size yb := by
  let f := fun p : Fin t × Fin t × Fin t × Fin t =>
    (ay (merge hx p.2.1 p.2.2.1), yb p.2.2.2)
  let P := fun p : Fin t × Fin t × Fin t × Fin t =>
    other xb p.1 p.2.1 ∧ xa p.2.2.1 = xa p.1 ∧ ay p.2.2.2 = ay p.1
  let Q := fun p : Fin n × Fin n => used ay p.1 ∧ used yb p.2
  have ht := fin_once t
  have hn := fin_once n
  have j := inject_count (cart_once ht (cart_once ht (cart_once ht ht)))
    (cart_once hn hn) P Q f (fun _ _ => ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩)
    (fun _ _ hp hq he => decorated hx ha hy h sx sy sb su hp hq he)
  simp only [P,Q,cart_sum,bit_and,times,timesR,other_sum] at j
  exact j

/-! ## Clearing the reciprocals of the side multiplicities -/

private theorem deg_bounds (e : Slot n t) (i : Fin t) :
    0 < deg e i ∧ deg e i ≤ t := by
  unfold deg
  constructor
  · have h := point_le (List.finRange t) (fun j => bit (e j=e i)) (List.mem_finRange i)
    change bit (e i=e i) ≤ _ at h
    rw [bit_on rfl] at h
    exact h
  · apply Nat.le_trans (m := sum (List.finRange t) (fun _ => 1))
    · apply mono
      intro j
      unfold bit
      split <;> omega
    · simp [const_sum]

private theorem common (t : Nat) : ∃ M, 0 < M ∧ ∀ d, 0 < d → d ≤ t → d ∣ M := by
  induction t with
  | zero => exact ⟨1, Nat.zero_lt_one, fun d hd h => (Nat.not_le_of_lt hd h).elim⟩
  | succ t ih =>
    obtain ⟨M,hM,h⟩ := ih
    refine ⟨M*(t+1), Nat.mul_pos hM (Nat.succ_pos _), ?_⟩
    intro d hd he
    rcases Nat.eq_or_lt_of_le he with rfl | ht
    · exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (h d hd (by omega)) (Nat.dvd_mul_right _ _)

private def coeff (M : Nat) (e : Slot n t) (i : Fin t) := M / deg e i

private theorem mul_coeff (M : Nat) (hd : ∀ d, 0 < d → d ≤ t → d ∣ M)
    (e : Slot n t) (i : Fin t) : deg e i * coeff M e i = M :=
  Nat.mul_div_cancel' (hd _ (deg_bounds e i).1 (deg_bounds e i).2)

private theorem column (M : Nat) (hd : ∀ d, 0 < d → d ≤ t → d ∣ M)
    (e : Slot n t) (z : Fin n) :
    sum (List.finRange t) (fun j => coeff M e j * bit (z=e j)) = M * bit (used e z) := by
  by_cases hu : used e z
  · rw [bit_on hu, Nat.mul_one]
    obtain ⟨i,rfl⟩ := hu
    have hf : (fun j => coeff M e j * bit (e i=e j)) =
        fun j => bit (e j=e i) * coeff M e i := by
      funext j
      by_cases h : e j = e i
      · have he : deg e j = deg e i := by simp only [deg,h]
        rw [bit_on h,bit_on h.symm,Nat.one_mul,Nat.mul_one]
        unfold coeff
        rw [he]
      · rw [bit_off h,bit_off (Ne.symm h)]
        simp
    rw [hf, timesR]
    exact mul_coeff M hd e i
  · have hf : (fun j => coeff M e j * bit (z=e j)) = fun _ => 0 := by
      funext j
      rw [bit_off (show z ≠ e j from fun h => hu ⟨j,h.symm⟩), Nat.mul_zero]
    rw [hf, const_sum, bit_off hu, Nat.mul_zero, Nat.mul_zero]

private theorem sum_coeff (M : Nat) (hd : ∀ d, 0 < d → d ≤ t → d ∣ M)
    (e : Slot n t) : sum (List.finRange t) (coeff M e) = M * size e := by
  have f := fubini (List.finRange t) (List.finRange n)
    (fun j z => coeff M e j * bit (z=e j))
  simp only [column M hd, times, fin_once n _, Nat.mul_one] at f
  exact f

private theorem sum_loss (M : Nat) (hd : ∀ d, 0 < d → d ≤ t → d ∣ M)
    (e : Slot n t) :
    sum (List.finRange t) (fun i => M - coeff M e i) = M * (t-size e) := by
  have he := plus (List.finRange t) (fun i => M - coeff M e i) (coeff M e)
  have hf : (fun i => M - coeff M e i + coeff M e i) = fun _ => M := by
    funext i
    exact Nat.sub_add_cancel (Nat.div_le_self _ _)
  rw [hf, const_sum, List.length_finRange, sum_coeff M hd, Nat.mul_comm t] at he
  rw [Nat.mul_sub]
  omega

/-! ## Exact one-orientation estimate -/

/-- Use the factor 1−1/d itself rather than its fourth root: its
    fourth power can only be smaller. This avoids any degree cutoff. -/
private theorem loss_bound {M : Nat} (hd : ∀ d, 0 < d → d ≤ t → d ∣ M)
    (xa ay xb : Slot n t) (i : Fin t) :
    (M-coeff M xb i)^4 ≤
      M * weight xa ay xb i * coeff M xb i * coeff M xa i * coeff M ay i := by
  let u := M-coeff M xb i
  have hu : u ≤ M := Nat.sub_le _ _
  have h1 : (deg xb i-1) * coeff M xb i = u := by
    rw [Nat.sub_mul, mul_coeff M hd, Nat.one_mul]
  calc
    u^4 = u * u * u * u := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    _ ≤ M * u * M * M :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hu) hu) hu
    _ = M * ((deg xb i-1)*coeff M xb i) * (deg xa i*coeff M xa i) *
        (deg ay i*coeff M ay i) := by
      rw [h1, mul_coeff M hd, mul_coeff M hd]
    _ = _ := by unfold weight; ac_rfl

private theorem oriented {x a y b xa ay yb xb : Slot n t}
    (hx : Corner x a b) (ha : Corner a x y) (hy : Corner y a b)
    (h : Hits x a y b)
    (sx : Side xa x a) (sy : Side ay y a) (sb : Side yb y b) (su : Side xb x b) :
    (t-size xb)^4 ≤ (size xa*size ay*size yb*size xb)*size ay := by
  obtain ⟨M,hM,hd⟩ := common t
  have hp := path_bound hx ha hy h sx sy sb su
  have hh := holder (List.finRange t) (fun i => M * weight xa ay xb i)
    (coeff M xb) (coeff M xa) (coeff M ay)
    (fun i => M - coeff M xb i) (loss_bound hd xa ay xb)
  rw [sum_loss M hd, times, sum_coeff M hd, sum_coeff M hd, sum_coeff M hd,
    Nat.mul_pow] at hh
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := 4) hM)
  apply Nat.le_trans hh
  calc
    _ ≤ M*(size ay*size yb)*(M*size xb)*(M*size xa)*(M*size ay) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left M hp)))
    _ = _ := by
      rw [show M^4=M*M*M*M by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]]
      ac_rfl

private theorem mean_bound (a b c d : Nat) :
    (a+b+c+d)^4 ≤ 64*(a^4+b^4+c^4+d^4) := by
  have h := holder [a,b,c,d] (fun e => e^4) (fun _ => 1)
    (fun _ => 1) (fun _ => 1) (fun e => e) (by simp)
  simp only [sum,Nat.add_zero,← Nat.add_assoc] at h
  omega

private theorem combine (t A B C D : Nat)
    (h₁ : (t-D)^4 ≤ (A*B*C*D)*B)
    (h₂ : (t-C)^4 ≤ (B*A*D*C)*A)
    (h₃ : (t-A)^4 ≤ (D*C*B*A)*C)
    (h₄ : (t-B)^4 ≤ (C*D*A*B)*D) :
    4*(4*t-(A+B+C+D))^4 ≤ (A+B+C+D)^5 := by
  rw [show B*A*D*C=A*B*C*D by ac_rfl] at h₂
  rw [show D*C*B*A=A*B*C*D by ac_rfl] at h₃
  rw [show C*D*A*B=A*B*C*D by ac_rfl] at h₄
  have hm := mean_bound (t-A) (t-B) (t-C) (t-D)
  have hu : 4*t-(A+B+C+D) ≤ (t-A)+(t-B)+(t-C)+(t-D) := by omega
  have hv := Nat.le_trans (Nat.pow_le_pow_left hu 4) hm
  have hj := Nat.mul_le_mul_right (A+B+C+D) (four_ag A B C D)
  rw [Nat.pow_succ (A+B+C+D) 4]
  apply Nat.le_trans _ hj
  rw [Nat.mul_assoc]
  simp only [Nat.mul_add (A*B*C*D)]
  change _ ≤ 256 * _
  omega

/-! ## The finite bound, first in side counts and then in variables -/

/-- Count only the *used* sides. The slot functions index a list of t
    squares and need not exhaust a vertex class. -/
def sides (xa ay yb xb : Slot n t) := size xa + size ay + size yb + size xb

/-- In terms of the total number e of used sides, counted separately
    by class, disjointness between side classes is unnecessary. -/
theorem complete_upper_sides {x a y b xa ay yb xb : Slot n t}
    (hx : Corner x a b) (ha : Corner a x y)
    (hy : Corner y a b) (hb : Corner b x y)
    (sx : Side xa x a) (sy : Side ay y a) (sb : Side yb y b) (su : Side xb x b)
    (hw : Private x a y b xa ay yb xb) :
    4 * (4*t - sides xa ay yb xb)^4 ≤ (sides xa ay yb xb)^5 := by
  have h := hits hw
  apply combine t (size xa) (size ay) (size yb) (size xb)
  · exact oriented hx ha hy h sx sy sb su
  · exact oriented hy ha.flip hx h.xy sy sx su sb
  · exact oriented hx.flip hb hy.flip h.ab su sb sy sx
  · exact oriented hy.flip hb.flip hx.flip h.xy.ab sb su sx sy

private theorem used_exclusive {e f : Slot n t}
    (h : ∀ i j, e i ≠ f j) (z : Fin n) : used e z → ¬used f z := by
  rintro ⟨i,hi⟩ ⟨j,hj⟩
  exact h i j (hi.trans hj.symm)

theorem sides_le {xa ay yb xb : Slot n t} (hs : Separate xa ay yb xb) :
    sides xa ay yb xb ≤ n := by
  unfold sides size
  rw [←plus,←plus,←plus]
  apply Nat.le_trans (m := sum (List.finRange n) (fun _ => 1))
  · apply mono
    intro z
    have h1 := used_exclusive (fun i j => (hs i j).1) z
    have h2 := used_exclusive (fun i j => (hs i j).2.1) z
    have h3 := used_exclusive (fun i j => (hs i j).2.2.1) z
    have h4 := used_exclusive (fun i j => (hs i j).2.2.2.1) z
    have h5 := used_exclusive (fun i j => (hs i j).2.2.2.2.1) z
    have h6 := used_exclusive (fun i j => (hs i j).2.2.2.2.2) z
    unfold bit
    grind
  · simp [const_sum]

/-- Finite complete-link bound: 4 (4t−n)₊⁴ ≤ n⁵. Equivalently over
    the reals, t ≤ (n/4)^(5/4) + n/4. We need disjoint bits only
    between the four side classes. There is no ambient asymptotic
    assertion here, and the hypotheses are not automatic for P₁. -/
theorem complete_upper {x a y b xa ay yb xb : Slot n t}
    (hx : Corner x a b) (ha : Corner a x y)
    (hy : Corner y a b) (hb : Corner b x y)
    (sx : Side xa x a) (sy : Side ay y a) (sb : Side yb y b) (su : Side xb x b)
    (hs : Separate xa ay yb xb) (hw : Private x a y b xa ay yb xb) :
    4 * (4*t - n)^4 ≤ n^5 := by
  have h := sides_le hs
  have g := complete_upper_sides hx ha hy hb sx sy sb su hw
  exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left
    (Nat.sub_le_sub_left h (4*t)) 4)) (Nat.le_trans g (Nat.pow_le_pow_left h 5))

end
end P1.Complete

#print axioms P1.Complete.complete_upper_sides
#print axioms P1.Complete.sides_le
#print axioms P1.Complete.complete_upper
