import PunctureTwo

/-!
# Erasing a bit: what if the witness need not be a legal permutation?

Here the current test may reject with *any* word. This is different
from P1.Relative and P2.Relative: in fact both ordinary problems
have quadratic growth. For any k with 2k+1 ≤ n the same list of
k(k−1)/2 test indices works for either erasure and even if we put
the excluded permutation back. The only private bad word needed
is 00100111 after normalizing the column order.

Conversely even ordered lists, with the two choices allowed to vary
at each test, have size at most n(n+1)/2. This uses the triangular
quadratic test already proved for Q₁, not the relative bounds.
-/

namespace Erasure

open P1 (Word Eight evaluate)

structure Mode where
  eraseZero : Bool
  restore : Bool

def accepts (m : Mode) (z : Word) : Prop :=
  if m.eraseZero then (if m.restore then P2.Q z else P2.P z)
  else (if m.restore then P1.Q z else P1.P z)

def Private (n t : Nat) (m : Fin t → Mode) : Prop :=
  ∃ f : Fin t → Eight (Fin n), ∀ i, ∃ σ : Fin n → Bool,
    ∀ j, accepts (m j) (evaluate σ (f j)) ↔ j ≠ i

def Chain (n t : Nat) (m : Fin t → Mode) : Prop :=
  ∃ f : Fin t → Eight (Fin n), ∀ i, ∃ σ : Fin n → Bool,
    ¬ accepts (m i) (evaluate σ (f i)) ∧
    ∀ j, j < i → accepts (m j) (evaluate σ (f j))

variable {n t k : Nat} {m : Fin t → Mode}

theorem Private.chain (h : Private n t m) : Chain n t m := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,fun i => ?_⟩
  obtain ⟨σ,hσ⟩ := hf i
  exact ⟨σ,fun e => (hσ i).mp e rfl,fun j hj => (hσ j).mpr (by omega)⟩

def base {D : Type} (m : Mode) (z : Eight D) :=
  if m.eraseZero then P2.transpose23 z else z

def aux {D : Type} (z : Eight D) : Eight D :=
  let (x,_,_,b,y,u,w,_) := z
  (w,b,x,b,u,y,x,y)

set_option synthInstance.maxSize 2048 in
local instance : DecidableEq Word := inferInstance

private theorem aux₁ (z : Word) : P1.P z ↔ P1.Q z ∧ P1.Q (aux z) := by
  constructor
  · intro h
    refine ⟨Or.inr h,?_⟩
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  · rintro ⟨h,h₁⟩
    exact h.resolve_left (fun e => (by decide : ¬ P1.Q (aux P1.target)) (e ▸ h₁))

private theorem aux₂ (z : Word) : P2.P z ↔ P2.Q z ∧ P1.Q (aux z) := by
  constructor
  · intro h
    refine ⟨Or.inr h,?_⟩
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
  · rintro ⟨h,h₁⟩
    exact h.resolve_left (fun e => (by decide : ¬ P1.Q (aux P2.target)) (e ▸ h₁))

theorem reduce {D : Type} (m : Mode) (σ : D → Bool) (c : Eight D) :
    accepts m (evaluate σ c) ↔
      P1.Q (evaluate σ (base m c)) ∧ (m.restore = true ∨ P1.Q (evaluate σ (aux c))) := by
  rcases m with ⟨e,r⟩
  have h₁ : evaluate σ (P2.transpose23 c) = P2.transpose23 (evaluate σ c) := rfl
  have h₂ : evaluate σ (aux c) = aux (evaluate σ c) := rfl
  cases e <;> cases r <;>
    simp only [base,accepts,Bool.false_eq_true,if_true,if_false,
      true_or,false_or,and_true,h₁,h₂,P2.normalize,aux₁,aux₂]

private theorem constants {m : Mode} (b : Bool) (w : Eight (Fin n)) :
    ¬accepts m (evaluate (fun _ => b) w) := by
  rcases m with ⟨e,r⟩
  rcases w with ⟨x,a,s,d,y,u,q,v⟩
  change ¬accepts ⟨e,r⟩ (b,b,b,b,b,b,b,b)
  cases b <;> cases e <;> cases r <;> simp [accepts,P1.Q,P2.Q,P1.P,P2.P,P1.target,P2.target]

theorem Chain.toQ (h : Chain n t m) :
    ∃ c : Fin t → Eight (Fin n), ∃ σ : Fin t → Fin n → Bool,
      (∀ i, ∃ a, σ i a = true) ∧ (∀ j, ¬P1.Q (evaluate (σ j) (c j))) ∧
      ∀ i j, j < i → P1.Q (evaluate (σ i) (c j)) := by
  obtain ⟨f,hf⟩ := h
  have witness (i : Fin t) : ∃ σ : Fin n → Bool,
      (∃ a, σ a = true) ∧ ¬accepts (m i) (evaluate σ (f i)) ∧
      ∀ j, j < i → accepts (m j) (evaluate σ (f j)) := by
    obtain ⟨σ,h₁,h₂⟩ := hf i
    by_cases he : ∃ a, σ a = true
    · exact ⟨σ,he,h₁,h₂⟩
    · have hz : σ = fun _ => false :=
        funext fun a => (Bool.not_eq_true _).mp fun e => he ⟨a,e⟩
      subst σ
      exact ⟨fun _ => true,⟨(f i).1,rfl⟩,constants true _,fun j hj =>
        (constants false _ (h₂ j hj)).elim⟩
  let σ := fun i => Classical.choose (witness i)
  have hw (i : Fin t) := Classical.choose_spec (witness i)
  have test (j : Fin t) : ∃ c : Eight (Fin n),
      ¬P1.Q (evaluate (σ j) c) ∧ ∀ i, j < i → P1.Q (evaluate (σ i) c) := by
    by_cases he : P1.Q (evaluate (σ j) (base (m j) (f j)))
    · have hbad : ¬( (m j).restore = true ∨ P1.Q (evaluate (σ j) (aux (f j))) ) :=
        fun h => (hw j).2.1 ((reduce _ _ _).mpr ⟨he,h⟩)
      exact ⟨aux (f j),fun h => hbad (.inr h),fun i hi =>
        ((reduce _ _ _).mp ((hw i).2.2 j hi)).2.resolve_left (fun h => hbad (.inl h))⟩
    · exact ⟨base (m j) (f j),he,fun i hi =>
        ((reduce _ _ _).mp ((hw i).2.2 j hi)).1⟩
  exact ⟨fun i => Classical.choose (test i),σ,fun i => (hw i).1,
    fun j => (Classical.choose_spec (test j)).1,
    fun i j hj => (Classical.choose_spec (test j)).2 i hj⟩

theorem Chain.upper (h : Chain n t m) : t ≤ n*(n+1)/2 := by
  obtain ⟨c,σ,hz,hf,hp⟩ := h.toQ
  simpa only [List.length_finRange] using
    P1.OrderedSwitch.bad_bound (List.finRange t) (P1.Ordered.indices t)
      c σ hz (fun i _ => hf i) hp

theorem Private.upper (h : Private n t m) : t ≤ n*(n+1)/2 := h.chain.upper

/- The strict upper triangle of the k×k board. -/
private theorem pairs (k : Nat) :
    ∃ p : Fin (k*(k-1)/2) → Fin k × Fin k,
      (∀ j, (p j).1 < (p j).2) ∧ ∀ i j, p i = p j → i = j := by
  induction k with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨p,hp,hin⟩ := ih
    have h₀ : (k+1)*(k+1-1)/2 = k + k*(k-1)/2 := by
      rw [Nat.add_sub_cancel,Nat.succ_mul,Nat.mul_sub,Nat.mul_one]
      have : k ≤ k*k := by
        by_cases h : k = 0
        · simp [h]
        · exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [h₀]
    let q : Fin (k + k*(k-1)/2) → Fin (k+1) × Fin (k+1) :=
      Fin.addCases (fun i => (0,i.succ)) (fun i => ((p i).1.succ,(p i).2.succ))
    refine ⟨q,?_,?_⟩
    · intro j
      induction j using Fin.addCases <;>
        simp [q,Fin.addCases_left,Fin.addCases_right,hp]
    · intro i j
      induction i using Fin.addCases <;> induction j using Fin.addCases <;>
        simp [q,Fin.addCases_left,Fin.addCases_right]
      · exact fun e => congrArg _ e
      · intro h; have := congrArg Fin.val h; simp at this
      · intro h; have := congrArg Fin.val h; simp at this
      · intro h g
        exact congrArg _ (hin _ _ (Prod.ext h g))

private def board {D : Type} (z a b na nb : D) : Eight D :=
  (z,a,na,b,z,nb,nb,na)

private theorem square (m : Mode) (a b : Bool) :
    accepts m (base m (board false a b (!a) (!b))) ↔ a = true ∨ b = true := by
  rcases m with ⟨e,r⟩
  cases e <;> cases r <;> cases a <;> cases b <;>
    simp only [accepts,if_true,if_false,Bool.false_eq_true] <;> decide

/-- Each endpoint has two labels. A third kind of label, common to all
    tests, carries zero in every chosen witness. This is not a constant
    built into the predicate. -/
theorem lower (hk : 2*k+1 ≤ n) (m : Fin (k*(k-1)/2) → Mode) :
    Private n (k*(k-1)/2) m := by
  obtain ⟨p,hp,hin⟩ := pairs k
  let a : Fin k → Fin n := fun i => ⟨i.val,by omega⟩
  let b : Fin k → Fin n := fun i => ⟨k + i.val,by omega⟩
  let z : Fin n := ⟨2*k,by omega⟩
  refine ⟨fun j => base (m j) (board z (a (p j).1) (a (p j).2)
      (b (p j).1) (b (p j).2)),fun i => ?_⟩
  let x := (p i).1.val
  let y := (p i).2.val
  let seen : Fin k → Bool := fun u => decide (u.val ≠ x ∧ u.val ≠ y)
  let σ : Fin n → Bool := fun u =>
    if u.val < k then decide (u.val ≠ x ∧ u.val ≠ y)
    else decide (u.val = k+x ∨ u.val = k+y)
  have hz : σ z = false := by
    have hx : x < k := (p i).1.isLt
    have hy : y < k := (p i).2.isLt
    simp only [σ,z,if_neg (by omega : ¬ 2*k < k),decide_eq_false_iff_not]
    omega
  have ha (u : Fin k) : σ (a u) = seen u := by simp [σ,a,seen]
  have hb (u : Fin k) : σ (b u) = !seen u := by
    simp [σ,b,seen,show ¬ k+u.val < k by omega]
  refine ⟨σ,fun j => ?_⟩
  have he (w : Eight (Fin n)) : evaluate σ (base (m j) w) =
      base (m j) (evaluate σ w) := by
    unfold base
    split <;> rfl
  rw [he]
  change accepts (m j) (base (m j) (board (σ z) (σ (a (p j).1))
    (σ (a (p j).2)) (σ (b (p j).1)) (σ (b (p j).2)))) ↔ _
  rw [hz,ha,ha,hb,hb,square]
  simp only [seen,decide_eq_true_eq]
  constructor
  · intro h e
    subst j
    simp [x,y] at h
  · intro h
    have hi : x < y := hp i
    have hj := hp j
    apply Classical.byContradiction
    intro h₀
    apply h
    apply hin
    apply Prod.ext <;> apply Fin.ext
    · change (p j).1.val = x
      omega
    · change (p j).2.val = y
      omega

end Erasure

#print axioms Erasure.reduce
#print axioms Erasure.Chain.toQ
#print axioms Erasure.Chain.upper
#print axioms Erasure.Private.upper
#print axioms Erasure.lower
