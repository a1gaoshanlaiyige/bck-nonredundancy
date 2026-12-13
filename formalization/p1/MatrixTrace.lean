import Std

/-!
# A finite-dimensional trace estimate, over the rationals

The rows have private coordinates, i.e. they give a literal identity
minor. No basis or rank API is needed: elimination first clears selected
features at a cost of at most one row apiece. Orthogonal elimination
then constructs a projection of trace equal to the number of rows.
-/

namespace P1.Trace
variable {A B I : Type}

def sum : List A → (A → Rat) → Rat
  | [], _ => 0
  | a :: l, f => f a + sum l f

theorem const_sum (l : List A) (k : Rat) :
    sum l (fun _ => k) = l.length*k := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => simp only [sum, ih, List.length_cons, Rat.natCast_add]; grind

theorem plus (l : List A) (f g : A → Rat) :
    sum l (fun x => f x + g x) = sum l f + sum l g := by
  induction l with
  | nil => simp only [sum,Rat.add_zero]
  | cons a l ih => simp only [sum,ih]; grind

theorem times (l : List A) (k : Rat) (f : A → Rat) :
    sum l (fun x => k * f x) = k * sum l f := by
  induction l with
  | nil => simp [sum]
  | cons a l ih => simp only [sum, ih, Rat.mul_add]

theorem mono (l : List A) {f g : A → Rat} (h : ∀ i ∈ l, f i ≤ g i) :
    sum l f ≤ sum l g := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [sum]; grind

theorem nonneg (l : List A) {f : A → Rat} (h : ∀ i ∈ l, 0 ≤ f i) :
    0 ≤ sum l f := by
  simpa only [const_sum, Rat.mul_zero] using mono l (f:=fun _=>0) h

theorem square (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have := Rat.mul_nonneg hn hn
    grind

theorem map_sum (l : List A) (f : A → B) (g : B → Rat) :
    sum (l.map f) g = sum l (fun x => g (f x)) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, sum, ih]

theorem append_sum (l r : List A) (f : A → Rat) :
    sum (l ++ r) f = sum l f + sum r f := by
  induction l with
  | nil => simp only [sum, List.nil_append, Rat.zero_add]
  | cons x l ih => simp only [List.cons_append, sum, ih, Rat.add_assoc]

def cart (l : List A) (r : List B) := l.flatMap fun x => r.map fun y => (x,y)

theorem cart_sum (l : List A) (r : List B) (f : A × B → Rat) :
    sum (cart l r) f = sum l (fun x => sum r (fun y => f (x,y))) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change sum (r.map (fun y => (x,y)) ++ cart l r) f = _
    rw [append_sum, map_sum, ih, sum]

theorem cart_length (l : List A) (r : List B) :
    (cart l r).length = l.length*r.length := by
  induction l with
  | nil => simp [cart]
  | cons x l ih =>
    change (r.map (fun y => (x,y)) ++ cart l r).length = _
    rw [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul]
    omega

theorem cart_mem (l : List A) (r : List B) (x : A) (y : B) :
    (x,y) ∈ cart l r ↔ x ∈ l ∧ y ∈ r := by
  simp [cart]

def axpy (f g : A → Rat) (c : Rat) := fun a => f a + c * g a

def dot (l : List A) (f g : A → Rat) : Rat := sum l (fun a => f a * g a)

theorem dot_comm (l : List A) (f g : A → Rat) :
    dot l f g = dot l g f := by
  apply congrArg (sum l)
  funext a; exact Rat.mul_comm _ _

theorem dot_axpy (l : List A) (f g h : A → Rat) (c : Rat) :
    dot l f (axpy g h c) = dot l f g + c * dot l f h := by
  unfold dot
  rw [← times,← plus]
  apply congrArg (sum l)
  funext a; unfold axpy; grind

theorem dot_pos (l : List A) (f : A → Rat) (a : A) (ha : a ∈ l) (hp : f a = 1) :
    0 < dot l f f := by
  unfold dot
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [sum]
    rcases List.mem_cons.mp ha with he | he
    · subst x
      have h := nonneg l (f:=fun y => f y * f y) (fun _ _ => square _)
      rw [hp]; grind
    · have := ih he; have := square (f x); grind

/-- A predicate closed under linear combinations. -/
def Closed (W : (A → Rat) → Prop) : Prop :=
  W (fun _ => 0) ∧ ∀ f g c, W f → W g → W (axpy f g c)

def Minor (r : List I) (V : I → A → Rat) (p : I → A) : Prop :=
  (∀ i ∈ r, V i (p i) = 1) ∧
    ∀ i ∈ r, ∀ j ∈ r, i ≠ j → V i (p j) = 0

/-- Put zeros in the prescribed coordinates, preserving a private
    coordinate for every row retained. No restriction is placed on
    the remaining coordinate values. -/
theorem eliminate [DecidableEq I] {W : (A → Rat) → Prop} (hw : Closed W)
    (p : I → A) (r : List I) (hn : r.Nodup)
    (V : I → A → Rat) (hv : ∀ i ∈ r, W (V i)) (hp : Minor r V p)
    (kill : List A) :
    ∃ s : List I, ∃ U : I → A → Rat, s.Nodup ∧ (∀ i ∈ s, i ∈ r) ∧
      r.length ≤ s.length + kill.length ∧ Minor s U p ∧
      (∀ i ∈ s, W (U i)) ∧ ∀ i ∈ s, ∀ a ∈ kill, U i a = 0 := by
  induction kill generalizing r V with
  | nil => exact ⟨r,V,hn,fun _ h=>h,by simp,hp,hv,fun _ _ _ h => by simp at h⟩
  | cons a k ih =>
    obtain ⟨s,U,hs,hr,hc,hm,hh,hz⟩ := ih r hn V hv hp
    by_cases he : ∃ j ∈ s, U j a ≠ 0
    · obtain ⟨j,hj,hj'⟩ := he
      let t := s.erase j
      have ht : ∀ i ∈ t, i ∈ s := fun _ h => List.mem_of_mem_erase h
      have hjt : ∀ i ∈ t, j ≠ i := by
        intro i hi je
        subst i
        exact hs.not_mem_erase hi
      let R := fun i => axpy (U i) (U j) (-(U i a / U j a))
      refine ⟨t,R,hs.erase j,fun i h => hr i (ht i h),?_,⟨?_,?_⟩,?_,?_⟩
      · rw [List.length_cons]
        unfold t
        rw [List.length_erase_of_mem hj]; omega
      · intro i hi
        simp only [R,axpy,hm.1 i (ht i hi), hm.2 j hj i (ht i hi) (hjt i hi),
          Rat.mul_zero,Rat.add_zero]
      · intro i hi q hq hne
        simp only [R,axpy,hm.2 i (ht i hi) q (ht q hq) hne,
          hm.2 j hj q (ht q hq) (hjt q hq),Rat.mul_zero,Rat.add_zero]
      · intro i hi
        exact hw.2 _ _ _ (hh i (ht i hi)) (hh j hj)
      · intro i hi z h
        rcases List.mem_cons.mp h with h' | h'
        · subst z
          change U i a + -(U i a / U j a) * U j a = 0
          rw [Rat.neg_mul, Rat.div_mul_cancel hj',Rat.add_neg_cancel]
        · simp only [R,axpy,hz i (ht i hi) z h', hz j hj z h',Rat.mul_zero,Rat.add_zero]
    · refine ⟨s,U,hs,hr,by rw [List.length_cons]; omega,hm,hh,?_⟩
      intro i hi z h
      rcases List.mem_cons.mp h with h' | h'
      · exact Classical.byContradiction fun hne => he ⟨i,hi,h' ▸ hne⟩
      · exact hz i hi z h'

private theorem trace_add (l : List A) (v : A → Rat)
    (h : 0 < dot l v v) :
    sum l (fun a => (v a / dot l v v)* v a) = 1 := by
  let z := dot l v v
  have hz : z ≠ 0 := by unfold z; grind
  suffices hh : z * sum l (fun a => (v a / z)*v a) = z * 1 by
    apply Rat.le_antisymm
    · apply Rat.le_of_mul_le_mul_left _ h; exact hh ▸ Rat.le_refl
    · apply Rat.le_of_mul_le_mul_left _ h; exact hh.symm ▸ Rat.le_refl
  rw [←times, Rat.mul_one]
  change _ = sum l (fun a => v a * v a)
  apply congrArg (sum l)
  funext a
  rw [←Rat.mul_assoc, Rat.mul_comm z, Rat.div_mul_cancel hz]

private theorem projection {W : (A → Rat) → Prop} (hw : Closed W)
    (p : I → A) (l : List A) (r : List I) (hn : r.Nodup)
    (V : I → A → Rat) (hv : ∀ i ∈ r, W (V i)) (hp : Minor r V p)
    (hm : ∀ i ∈ r, p i ∈ l) :
    ∃ Q : A → A → Rat, (∀ a, W (Q a)) ∧ (∀ a, dot l (Q a) (Q a) = Q a a) ∧
      sum l (fun a => Q a a) = r.length ∧
      ∀ u, (∀ i ∈ r, dot l u (V i) = 0) → ∀ a, dot l u (Q a) = 0 := by
  induction r generalizing V with
  | nil =>
    refine ⟨fun _ _ => 0,fun _ => hw.1,?_,?_,?_⟩
    · intro a; simp only [dot, Rat.mul_zero, const_sum]
    · simp [const_sum]
    · intro u _ a; simp only [dot,Rat.mul_zero,const_sum]
  | cons i r ih =>
    obtain ⟨hni,hnr⟩ := List.nodup_cons.mp hn
    have hi : i ∈ i::r := by simp
    have ht : ∀ j ∈ r, j ∈ i::r := fun j hj => List.mem_cons_of_mem _ hj
    have hne : ∀ j ∈ r, i ≠ j := fun j hj he => hni (he ▸ hj)
    let v := V i
    let z := dot l v v
    have hz : 0 < z := dot_pos l v (p i) (hm i hi) (hp.1 i hi)
    have hz' : z ≠ 0 := by grind
    let U := fun j => axpy (V j) v (-(dot l v (V j) / z))
    have yu : ∀ j ∈ r, W (U j) := fun j hj => hw.2 _ _ _ (hv _ (ht j hj)) (hv _ hi)
    have yp : Minor r U p := by
      constructor
      · intro j hj
        simp only [U,axpy,v,hp.1 j (ht _ hj),hp.2 i hi j (ht j hj) (hne j hj),
          Rat.mul_zero,Rat.add_zero]
      · intro j hj k hk he
        simp only [U,axpy,v,hp.2 j (ht _ hj) k (ht _ hk) he,
          hp.2 i hi k (ht k hk) (hne k hk),Rat.mul_zero,Rat.add_zero]
    obtain ⟨Q,hq,qd,qt,qu⟩ := ih hnr U yu yp (fun j hj => hm _ (ht _ hj))
    have orth : ∀ a, dot l v (Q a) = 0 := by
      apply qu
      intro j _
      unfold U
      rw [dot_axpy]
      change dot l v (V j) + -(dot l v (V j) / z) * z = 0
      rw [Rat.neg_mul, Rat.div_mul_cancel hz',Rat.add_neg_cancel]
    let P := fun a => axpy (Q a) v (v a / z)
    refine ⟨P, fun a => hw.2 _ _ _ (hq a) (hv _ hi), ?_, ?_, ?_⟩
    · intro a
      have ha : dot l (Q a) v = 0 := (dot_comm _ _ _).trans (orth a)
      unfold P
      rw [dot_axpy, dot_comm l _ (Q a), dot_axpy, ha, qd,
        dot_comm l _ v,dot_axpy,orth, Rat.mul_zero,Rat.add_zero,Rat.zero_add]
      change Q a a + v a / z * (v a / z * z) = _
      rw [Rat.div_mul_cancel hz']
      rfl
    · unfold P axpy
      rw [plus, qt,trace_add _ _ hz,List.length_cons,Rat.natCast_add]
      rfl
    · intro u hu a
      have hv' : dot l u v = 0 := hu i hi
      have huk : ∀ j ∈ r, dot l u (U j) = 0 := by
        intro j hj
        unfold U
        rw [dot_axpy, hv',hu j (ht _ hj),Rat.mul_zero,Rat.add_zero]
      unfold P
      rw [dot_axpy,qu u huk a,hv',Rat.mul_zero,Rat.add_zero]

/-- A point evaluation is small on the whole linear space, so the
    diagonal of the projection onto the private rows is small too. -/
theorem leverage {W : (A → Rat) → Prop} (hw : Closed W)
    (p : I → A) (l : List A) (r : List I) (hn : r.Nodup)
    (V : I → A → Rat) (hv : ∀ i ∈ r, W (V i)) (hp : Minor r V p)
    (hm : ∀ i ∈ r, p i ∈ l)
    (K C : Nat)
    (bound : ∀ f, W f → ∀ a ∈ l, (K : Rat) * (f a * f a) ≤ C * dot l f f) :
    K * r.length ≤ l.length * C := by
  obtain ⟨Q,hq,hd,ht,_⟩ := projection hw p l r hn V hv hp hm
  apply Rat.natCast_le_natCast.mp
  rw [Rat.natCast_mul, Rat.natCast_mul, ←ht, ←times, ←const_sum]
  apply mono
  intro a ha
  have hs : 0 ≤ Q a a := by
    rw [←hd a]; exact nonneg _ (fun _ _ => square _)
  by_cases h : 0 < Q a a
  · have he := bound _ (hq a) a ha
    rw [hd, ←Rat.mul_assoc] at he
    exact Rat.le_of_mul_le_mul_right he h
  · have hc : 0 ≤ (C:Rat) := Rat.natCast_nonneg
    have he : Q a a = 0 := by grind
    rw [he,Rat.mul_zero]
    exact hc

end P1.Trace
