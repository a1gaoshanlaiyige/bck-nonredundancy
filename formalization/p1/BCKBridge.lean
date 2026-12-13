import Unbounded
import AllNine

/-!
# The same BCK predicates on both sides of the bounds

The row/column definition in Affine coincides with the five row-major
words in AllNine, on all Boolean matrices. In particular no permutation
hypothesis is made on a rejecting witness. The ordered versions below
require each witness to pass only earlier tests. One-hot substitution
uses exactly three Boolean labels per ternary variable and no new test.
-/

namespace BCK
open BCK.Cycles

namespace Bridge

def flatten {D : Type} (m : Colour → Colour → D) : BoolBCK.Nine D :=
  ((m 0 0,m 0 1,m 0 2, m 1 0,m 1 1,m 1 2, m 2 0,m 2 1),m 2 2)

private def three {D : Type} (a b c : D) (i : Colour) : D :=
  if i = 0 then a else if i = 1 then b else c

def expand {D : Type} : BoolBCK.Nine D → Colour → Colour → D
  | ((x,a,s,b,y,u,w,v),z) => three (three x a s) (three b y u) (three w v z)

theorem expand_flatten {D : Type} (m : Colour → Colour → D) :
    expand (flatten m) = m := by
  funext i j
  have h : ∀ i : Colour, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases h i with rfl | rfl | rfl <;> rcases h j with rfl | rfl | rfl <;> rfl

theorem flatten_expand {D : Type} (w : BoolBCK.Nine D) : flatten (expand w) = w := by
  rcases w with ⟨⟨x,a,s,b,y,u,w,v⟩,z⟩
  rfl

theorem read {D : Type} (σ : D → Bool) (m : Colour → Colour → D) :
    BoolBCK.evaluate σ (flatten m) = flatten (fun i j => σ (m i j)) := rfl

set_option synthInstance.maxSize 2048 in
/-- The matrix and word predicates agree, without a promise on the input. -/
theorem equiv (m : Encoding.Matrix) :
    Encoding.BoolBCK m ↔ BoolBCK.P (flatten m) := by
  constructor
  · intro h
    let r := fun i => Classical.choose (h.1.1 i)
    have he : m = Encoding.oneHot r := by
      funext i j
      exact Classical.choose_spec (h.1.1 i) j
    rw [he] at h ⊢
    have hr := (Encoding.bits r).1.mpr h
    rcases hr with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;>
      simp only [flatten,Encoding.oneHot,a,b,c] <;> decide
  · intro h
    suffices ∀ w : BoolBCK.Word, BoolBCK.P w → Encoding.BoolBCK (expand w) by
      simpa only [expand_flatten] using this (flatten m) h
    intro w hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> decide

theorem passes {D : Type} (σ : D → Bool) (m : Colour → Colour → D) :
    Encoding.BoolBCK (fun i j => σ (m i j)) ↔
    BoolBCK.P (BoolBCK.evaluate σ (flatten m)) := by rw [read,equiv]

end Bridge

/-- At every index the current matrix fails; earlier matrices pass. -/
def OrderedBits (n t : Nat) : Prop :=
  ∃ f : Fin t → Colour → Colour → Fin n,
    ∀ i, ∃ σ : Fin n → Bool,
      ¬Encoding.BoolBCK (fun u v => σ (f i u v)) ∧
      ∀ j, j < i → Encoding.BoolBCK (fun u v => σ (f j u v))

/-- On ternary labels, too, no promise is made on a failing triple. -/
def OrderedColours (n t : Nat) : Prop :=
  ∃ f : Fin t → Colour → Fin n,
    ∀ i, ∃ σ : Fin n → Colour,
      ¬Good (σ (f i 0)) (σ (f i 1)) (σ (f i 2)) ∧
      ∀ j, j < i → Good (σ (f j 0)) (σ (f j 1)) (σ (f j 2))

variable {n t : Nat}

theorem NRBits.ordered (h : NRBits n t) : OrderedBits n t := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,fun i => ?_⟩
  obtain ⟨σ,hσ⟩ := hf i
  exact ⟨σ,fun e => (hσ i).mp e rfl,fun j hj => (hσ j).mpr (by omega)⟩

theorem NR.ordered (h : NR n t) : OrderedColours n t := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,fun i => ?_⟩
  obtain ⟨σ,hσ⟩ := hf i
  exact ⟨σ,fun e => (hσ i).mp e rfl,fun j hj => (hσ j).mpr (by omega)⟩

open Bridge

theorem nrBits_iff : NRBits n t ↔ BoolBCK.Ordinary n t := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun j => flatten (f j),fun i => ?_⟩
    obtain ⟨σ,hσ⟩ := hf i
    exact ⟨σ,fun j => (passes σ (f j)).symm.trans (hσ j)⟩
  · rintro ⟨c,hc⟩
    refine ⟨fun j => expand (c j),fun i => ?_⟩
    obtain ⟨σ,hσ⟩ := hc i
    refine ⟨σ,fun j => ?_⟩
    rw [passes,flatten_expand]
    exact hσ j

theorem orderedBits_iff : OrderedBits n t ↔ BoolBCK.Ordered n t := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun j => flatten (f j),fun i => ?_⟩
    obtain ⟨σ,hσ,gσ⟩ := hf i
    exact ⟨σ,fun e => hσ ((passes σ (f i)).mpr e),
      fun j hj => (passes σ (f j)).mp (gσ j hj)⟩
  · rintro ⟨c,hc⟩
    refine ⟨fun j => expand (c j),fun i => ?_⟩
    obtain ⟨σ,hσ,gσ⟩ := hc i
    have e (j : Fin t) : Encoding.BoolBCK (fun u v => σ (expand (c j) u v)) ↔
        BoolBCK.P (BoolBCK.evaluate σ (c j)) := by rw [passes,flatten_expand]
    exact ⟨σ,fun he => hσ ((e i).mp he),fun j hj => (e j).mpr (gσ j hj)⟩

namespace Bridge

def encode (f : Fin t → Colour → Fin n) (i : Fin t) (u v : Colour) : Fin (3*n) :=
  (Finite.Code.prodFin 3 n (by decide)).enc (v,f i u)

def lift (σ : Fin n → Colour) (p : Fin (3*n)) : Bool :=
  let y := (Finite.Code.prodFin 3 n (by decide)).dec p
  decide (y.1 = σ y.2)

theorem one_hot (f : Fin t → Colour → Fin n) (σ : Fin n → Colour) (i : Fin t) :
    Encoding.BoolBCK (fun u v => lift σ (encode f i u v)) ↔
    Good (σ (f i 0)) (σ (f i 1)) (σ (f i 2)) := by
  have he : (fun u v => lift σ (encode f i u v)) =
      Encoding.oneHot (fun u => σ (f i u)) := by
    funext u v
    simp only [lift,encode,Finite.Code.dec_enc,Encoding.oneHot]
  rw [he]
  exact (Encoding.bits _).1.symm

end Bridge

theorem NR.toBits (h : NR n t) : NRBits (3*n) t := by
  obtain ⟨f,hf⟩ := h
  refine ⟨encode f,fun i => ?_⟩
  obtain ⟨σ,hσ⟩ := hf i
  exact ⟨lift σ,fun j => (one_hot f σ j).trans (hσ j)⟩

theorem OrderedColours.toBits (h : OrderedColours n t) : OrderedBits (3*n) t := by
  obtain ⟨f,hf⟩ := h
  refine ⟨encode f,fun i => ?_⟩
  obtain ⟨σ,hσ,gσ⟩ := hf i
  exact ⟨lift σ,fun he => hσ ((one_hot f σ i).mp he),
    fun j hj => (one_hot f σ j).mpr (gσ j hj)⟩

theorem OrderedBits.upper (h : OrderedBits n t) : t^3 ≤ 56^3*n^4 :=
  (orderedBits_iff.mp h).upper

theorem NRBits.upper (h : NRBits n t) : t^3 ≤ 56^3*n^4 :=
  (nrBits_iff.mp h).upper

theorem OrderedColours.upper (h : OrderedColours n t) : t^3 ≤ 56^3*(3*n)^4 :=
  h.toBits.upper

theorem NR.upper (h : NR n t) : t^3 ≤ 56^3*(3*n)^4 :=
  h.toBits.upper

end BCK

#print axioms BCK.Bridge.equiv
#print axioms BCK.nrBits_iff
#print axioms BCK.orderedBits_iff
#print axioms BCK.NR.toBits
#print axioms BCK.OrderedColours.toBits
#print axioms BCK.OrderedBits.upper
#print axioms BCK.NRBits.upper
#print axioms BCK.OrderedColours.upper
#print axioms BCK.NR.upper
