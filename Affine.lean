import Slices

/-!
# The affine incidence graph and the Boolean one-hot substitution

The affine graph uses field laws from Lean's standard library. The existence
of finite fields of any specified size is not needed for these lemmas.
-/

namespace BCK.Affine
open BCK.Cycles BCK.Slices Lean.Grind

variable {K : Type} [Field K] [DecidableEq K]

def onLine (p l : K × K) : Bool :=
  decide (p.2 = l.1 * p.1 + l.2)

theorem noRectangle : NoRectangle (@onLine K _ _) := by
  rintro ⟨x, y⟩ ⟨z, w⟩ ⟨u, a⟩ ⟨v, b⟩
  simp only [onLine, decide_eq_true_eq, Prod.mk.injEq]
  intro h₁ h₂ h₃ h₄
  by_cases h : x = z
  · left; grind
  · have hn : x - z ≠ 0 := by grind
    have hi := Field.mul_inv_cancel hn
    have hp : (u-v)*(x-z) = 0 := by grind
    have hq : (u-v)*(x-z)*(x-z)⁻¹ = 0*(x-z)⁻¹ :=
      congrArg (fun k => k*(x-z)⁻¹) hp
    rw [Semiring.mul_assoc, hi, Semiring.mul_one, Semiring.zero_mul] at hq
    right; grind

/-- Parametrize each edge exactly once by abscissa, slope and intercept. -/
def param (t : K × K × K) : Edge (@onLine K _ _) :=
  ⟨((t.1, t.2.1 * t.1 + t.2.2), t.2), by simp [onLine]⟩

def readEdge (e : Edge (@onLine K _ _)) : K × K × K :=
  (e.val.1.1, e.val.2)

theorem read_param (t : K × K × K) : readEdge (param t) = t := rfl

theorem param_read (e : Edge (@onLine K _ _)) : param (readEdge e) = e := by
  rcases e with ⟨⟨⟨x,y⟩, ⟨m,b⟩⟩, h⟩
  simp only [onLine, decide_eq_true_eq] at h
  subst y
  rfl

#print axioms noRectangle
#print axioms read_param
#print axioms param_read

end BCK.Affine

namespace BCK.Encoding
open BCK.Cycles

abbrev Matrix := Colour → Colour → Bool

/-- Independent definition, by row and column conditions and the diagonal. -/
abbrev Single (r : Colour → Bool) : Prop :=
  ∃ j : Colour, ∀ i : Colour, r i = decide (i = j)

abbrev Perm (M : Matrix) : Prop :=
  (∀ i : Colour, Single (M i)) ∧ (∀ j : Colour, Single (fun i => M i j))

abbrev IdMatrix (M : Matrix) : Prop :=
  ∀ i j : Colour, M i j = decide (i = j)

abbrev BoolBCK (M : Matrix) : Prop := Perm M ∧ ¬IdMatrix M

def oneHot (row : Colour → Colour) : Matrix := fun i j => decide (j = row i)

set_option maxHeartbeats 4000000 in
theorem checkBits : ∀ a b c : Colour,
    let f : Colour → Colour := fun i => if i = 0 then a else if i = 1 then b else c
    (Good a b c ↔ BoolBCK (oneHot f)) ∧ (Target a b c ↔ IdMatrix (oneHot f)) := by
  decide

theorem bits (row : Colour → Colour) :
    (Good (row 0) (row 1) (row 2) ↔ BoolBCK (oneHot row)) ∧
    (Target (row 0) (row 1) (row 2) ↔ IdMatrix (oneHot row)) := by
  have eq : (fun i : Colour => if i = 0 then row 0 else if i = 1 then row 1 else row 2) =
      row := by
    funext i
    have h : ∀ i : Colour, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases h i with rfl | rfl | rfl <;> rfl
  have h := checkBits (row 0) (row 1) (row 2)
  dsimp only at h
  rw [eq] at h
  exact h

/-- A single assignment of bits to V × Colour works for all clauses.
    No consistency clauses are added. -/
theorem lift_bits {V C : Type} (clause : C → Colour → V) (i : C)
    (witness : V → Colour)
    (h : ∀ c, BCK.Slices.Correct (c = i)
      (witness (clause c 0)) (witness (clause c 1)) (witness (clause c 2))) :
    ∃ σ : V × Colour → Bool, ∀ c,
      let M : Matrix := fun u v => σ (clause c u, v)
      (c = i → IdMatrix M) ∧ (c ≠ i → BoolBCK M) := by
  refine ⟨fun p => decide (p.2 = witness p.1), ?_⟩
  intro c
  have hb := bits (fun u => witness (clause c u))
  exact ⟨fun hci => hb.2.mp ((h c).1 hci), fun hci => hb.1.mp ((h c).2 hci)⟩

#print axioms bits
#print axioms lift_bits

end BCK.Encoding
