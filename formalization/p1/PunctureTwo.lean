import MixedSwitch

/-!
# The erased-zero variant, in its original coordinate order

P₂, Q₂, R₂ as in arXiv:2610.38664v1, §5.2. The omitted entry is
(3,2), not (3,3). Exchanging columns 2 and 3 carries Q₂ to Q₁,
but it does NOT carry the forbidden permutation to the identity.
The mixed-target theorem accommodates the changed target.
-/

namespace P2
open P1 (Word Eight evaluate)

abbrev target : Word := (true,false,false, false,true,false, false,true)

abbrev P (z : Word) : Prop :=
  z = (true,false,false, false,false,true, false,false) ∨
  z = (false,true,false, true,false,false, false,true) ∨
  z = (false,true,false, false,false,true, true,false) ∨
  z = (false,false,true, true,false,false, false,false) ∨
  z = (false,false,true, false,true,false, true,false)

abbrev Q (z : Word) := z = target ∨ P z

def R (z : Word) (b : Bool) := (P z ∧ b = false) ∨ (Q z ∧ b = true)

def Relative (n t : Nat) : Prop :=
  ∃ f : Fin t → Eight (Fin n), ∀ i, ∃ σ : Fin n → Bool, ∀ c,
    (c = i → evaluate σ (f c) = target) ∧
    (c ≠ i → P (evaluate σ (f c)))

def Ordered (n t : Nat) : Prop :=
  ∃ f : Fin t → Eight (Fin n), ∀ i, ∃ σ : Fin n → Bool,
    evaluate σ (f i) = target ∧ ∀ j, j < i → P (evaluate σ (f j))

def Switched (n t : Nat) : Prop :=
  ∃ f : Fin t → Eight (Fin n) × Fin n, ∀ i, ∃ σ : Fin n → Bool, ∀ c,
    R (evaluate σ (f c).1) (σ (f c).2) ↔ c ≠ i

def OrderedSwitch (n t : Nat) : Prop :=
  ∃ f : Fin t → Eight (Fin n) × Fin n, ∀ i, ∃ σ : Fin n → Bool,
    ¬ R (evaluate σ (f i).1) (σ (f i).2) ∧
    ∀ j, j < i → R (evaluate σ (f j).1) (σ (f j).2)

variable {n t : Nat}

theorem Relative.ordered (h : Relative n t) : Ordered n t := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,fun i => ?_⟩
  obtain ⟨σ,hσ⟩ := hf i
  exact ⟨σ,(hσ i).1 rfl,fun j hj => (hσ j).2 (by omega)⟩

theorem Switched.ordered (h : Switched n t) : OrderedSwitch n t := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,fun i => ?_⟩
  obtain ⟨σ,hσ⟩ := hf i
  exact ⟨σ,fun e => (hσ i).mp e rfl,fun j hj => (hσ j).mpr (by omega)⟩

def transpose23 {A : Type} : Eight A → Eight A
  | (x,a,s,b,y,u,w,v) => (x,s,a,b,u,y,w,v)

set_option synthInstance.maxSize 1024 in
local instance wordDec : DecidableEq Word := inferInstance

/-- The identification checked on all 256 words, not just the six legal ones. -/
theorem normalize (z : Word) : P1.Q (transpose23 z) ↔ Q z := by
  have tab : ∀ x a s b y u w v : Bool,
      P1.Q (transpose23 (x,a,s,b,y,u,w,v)) ↔ Q (x,a,s,b,y,u,w,v) := by decide
  exact tab _ _ _ _ _ _ _ _

theorem Ordered.mixed (h : Ordered n t) : P1.Mixed n t := by
  obtain ⟨c,hc⟩ := h
  let σ := fun i => Classical.choose (hc i)
  have hh : ∀ i, evaluate (σ i) (c i) = target ∧
      ∀ j, j < i → P (evaluate (σ i) (c j)) :=
    fun i => Classical.choose_spec (hc i)
  refine ⟨fun i => transpose23 (c i),σ,fun i =>
    ⟨(normalize _).mpr (.inl (hh i).1),fun j hj =>
      ⟨(normalize _).mpr (.inr ((hh i).2 j hj)),?_⟩⟩⟩
  intro he
  have eq : evaluate (σ i) (c j) = evaluate (σ j) (c j) :=
    congrArg transpose23 he
  have hp := (hh i).2 j hj
  rw [eq,(hh j).1] at hp
  exact (by decide : ¬ P target) hp

theorem gate (z : Word) (b : Bool) :
    R z b ↔ P1.Gate (fun u => P (transpose23 u)) (transpose23 z) b := by
  rw [P1.Gate,normalize,show transpose23 (transpose23 z) = z from rfl]
  cases b <;> simp [R,Q] <;> grind

theorem OrderedSwitch.mixed (h : OrderedSwitch n t) : P1.MixedSwitch n t := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun i => transpose23 (f i).1,fun i => (f i).2,fun _ u => P (transpose23 u),?_⟩
  intro i
  obtain ⟨σ,hx,hy⟩ := hf i
  exact ⟨σ,fun e => hx ((gate _ _).mpr e),fun j hj => (gate _ _).mp (hy j hj)⟩

theorem Ordered.upper (h : Ordered n t) : t^3 ≤ 55^3*n^4 := h.mixed.upper

theorem Relative.upper (h : Relative n t) : t^3 ≤ 55^3*n^4 := h.ordered.upper

theorem OrderedSwitch.upper (h : OrderedSwitch n t) : t^3 ≤ 56^3*n^7 := h.mixed.upper

theorem Switched.upper (h : Switched n t) : t^3 ≤ 56^3*n^7 := h.ordered.upper

end P2

#print axioms P2.normalize
#print axioms P2.gate
#print axioms P2.Ordered.upper
#print axioms P2.Relative.upper
#print axioms P2.OrderedSwitch.upper
#print axioms P2.Switched.upper
