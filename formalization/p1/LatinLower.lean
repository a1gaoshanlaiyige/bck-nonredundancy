import ExactUpper

/-!
# Tests for constructing an ordered chain

A test gives one tuple for each mode. The initial line and gate have
the same intended truth table for all modes; the pair test is needed
only when z is zero and complementary pairs have been set up. The
variable z belongs to the same Fin n as all other labels.
-/

namespace Erasure.Latin

open P1 (Eight evaluate)

variable {n t k h : Nat} {D : Type}

set_option synthInstance.maxSize 2048 in
local instance word_dec : DecidableEq P1.Word := inferInstance

def latin (a b z : D) (m : Mode) : Eight D :=
  if m.eraseZero then (z,a,b,a,b,z,b,a) else (a,z,b,z,b,a,b,a)

def gate (a b z : D) (m : Mode) : Eight D :=
  if m.eraseZero then
    if m.restore then (a,z,b,b,z,a,z,z) else (z,a,b,b,z,a,a,z)
  else if m.restore then (a,b,z,b,a,z,z,z)
  else (z,b,a,a,z,b,b,a)

def disj (a b u v z : D) (m : Mode) : Eight D := base m (z,a,u,b,z,v,v,u)

def one (x y z : Bool) : Prop := x.toNat+y.toNat+z.toNat = 1

theorem latin_iff (a b z : D) (σ : D → Bool) (m : Mode) :
    accepts m (evaluate σ (latin a b z m)) ↔ one (σ a) (σ b) (σ z) := by
  rcases m with ⟨e,r⟩
  cases e <;> cases r <;> cases hx : σ a <;> cases hy : σ b <;> cases hz : σ z <;>
    simp only [latin,accepts,if_true,if_false,Bool.false_eq_true,evaluate,hx,hy,hz,one] <;>
    decide

theorem gate_iff (a b z : D) (σ : D → Bool) (m : Mode) :
    accepts m (evaluate σ (gate a b z m)) ↔ σ z = false ∧ σ b = !(σ a) := by
  rcases m with ⟨e,r⟩
  cases e <;> cases r <;> cases hx : σ a <;> cases hy : σ b <;> cases hz : σ z <;>
    simp only [gate,accepts,if_true,if_false,Bool.false_eq_true,evaluate,hx,hy,hz] <;>
    decide

theorem disj_iff (a b u v z : D) (σ : D → Bool) (m : Mode)
    (hz : σ z = false) (hu : σ u = !(σ a)) (hv : σ v = !(σ b)) :
    accepts m (evaluate σ (disj a b u v z m)) ↔ σ a = true ∨ σ b = true := by
  rcases m with ⟨e,r⟩
  cases e <;> cases r <;> cases hx : σ a <;> cases hy : σ b <;>
    simp only [disj,base,accepts,P2.transpose23,if_true,if_false,Bool.false_eq_true,
      evaluate,hu,hv,hz,hx,hy] <;> decide

theorem contradiction (z : D) (σ : D → Bool) (m : Mode) :
    ¬accepts m (evaluate σ (latin z z z m)) := by
  rw [latin_iff]
  cases σ z <;> unfold one <;> decide

theorem bit_pair (a : Bool) : one a (!a) false := by
  cases a <;> unfold one <;> decide

abbrev TestFamily (n : Nat) := Mode → Eight (Fin n)
abbrev Assign (n : Nat) := Fin n → Bool
abbrev Guard (n : Nat) := Assign n → Prop

def Holds (f : TestFamily n) (σ : Assign n) : Prop :=
  ∀ m, accepts m (evaluate σ (f m))

def Miss (f : TestFamily n) (σ : Assign n) : Prop :=
  ∀ m, ¬ accepts m (evaluate σ (f m))

/-- The witness for each step works for every choice of its mode and
    of the modes of all earlier steps. The postcondition need only
    suffice for admission by this segment and the input guard. -/
def Segment (l : Nat) (P Q : Guard n) : Prop :=
  ∃ f : Fin l → TestFamily n,
    (∀ i, ∃ σ, P σ ∧ Miss (f i) σ ∧ ∀ j, j < i → Holds (f j) σ) ∧
    ∀ σ, Q σ → P σ ∧ ∀ j, Holds (f j) σ

variable {P Q R : Guard n}

theorem Segment.single (f : TestFamily n)
    (wit : ∃ σ, P σ ∧ Miss f σ) (ok : ∀ σ, Q σ → P σ ∧ Holds f σ) :
    Segment 1 P Q := by
  obtain ⟨σ,h,h'⟩ := wit
  refine ⟨fun _ => f,fun i => ⟨σ,h,h',fun j hj => False.elim (by omega)⟩,?_⟩
  exact fun τ ht => ⟨(ok τ ht).1,fun _ => (ok τ ht).2⟩

theorem Segment.trans (l : Segment k P Q) (r : Segment h Q R) : Segment (k+h) P R := by
  obtain ⟨f,hf,fg⟩ := l
  obtain ⟨g,hg,gh⟩ := r
  refine ⟨Fin.addCases f g,?_,?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨σ,hP,miss,hpass⟩ := hf i
      refine ⟨σ,hP,by simpa using miss,?_⟩
      intro j
      induction j using Fin.addCases with
      | left j =>
        intro hj
        simp only [Fin.addCases_left]
        exact hpass j hj
      | right j =>
        intro hj
        have hlt : k + j.val < i.val := hj
        omega
    | right i =>
      obtain ⟨σ,hQ,miss,hpass⟩ := hg i
      refine ⟨σ,(fg σ hQ).1,by simpa using miss,?_⟩
      intro j
      induction j using Fin.addCases with
      | left j =>
        intro _
        simp only [Fin.addCases_left]
        exact (fg σ hQ).2 j
      | right j =>
        intro hj
        simp only [Fin.addCases_right]
        have hlt : k + j.val < k + i.val := hj
        exact hpass j (by omega)
  intro σ hR
  obtain ⟨hQ,hg'⟩ := gh σ hR
  obtain ⟨hP,hf'⟩ := fg σ hQ
  refine ⟨hP,?_⟩
  intro j
  induction j using Fin.addCases with
  | left j => simp only [Fin.addCases_left]; exact hf' j
  | right j => simp only [Fin.addCases_right]; exact hg' j

theorem Segment.chain (s : Segment t (fun _ : Assign n => True) Q)
    (m : Fin t → Mode) : Chain n t m := by
  obtain ⟨f,h,_⟩ := s
  refine ⟨fun i => f i (m i),?_⟩
  intro i
  obtain ⟨σ,_,miss,hpass⟩ := h i
  exact ⟨σ,miss (m i),fun j hj => hpass j hj (m j)⟩

/-- Disjoint labels for k pairs, a single z, and h extra labels.
    In the sharp construction h is either zero or one. -/
structure Wires (n k h : Nat) where
  z : Fin n
  a : Fin k → Fin n
  b : Fin k → Fin n
  extra : Fin h → Fin n
  assign : ∀ (x y : Fin k → Bool) (q : Bool) (e : Fin h → Bool),
    ∃ σ : Assign n, (∀ i, σ (a i) = x i) ∧ (∀ i, σ (b i) = y i) ∧
      σ z = q ∧ ∀ j, σ (extra j) = e j

def wires (cap : 2*k+1+h ≤ n) : Wires n k h where
  z := ⟨2*k,by omega⟩
  a i := ⟨i.val,by omega⟩
  b i := ⟨k+i.val,by omega⟩
  extra i := ⟨2*k+1+i.val,by omega⟩
  assign x y q e := by
    let σ : Fin n → Bool := fun j =>
      if a : j.val < k then x ⟨j.val,a⟩
      else if b : j.val < 2*k then y ⟨j.val-k,by omega⟩
      else if _d : j.val = 2*k then q
      else if c : j.val < 2*k+1+h then e ⟨j.val-(2*k+1),by omega⟩
      else false
    refine ⟨σ,?_,?_,?_,?_⟩
    · intro i
      simp [σ]
    · intro i
      simp [σ,show ¬k+i.val < k by omega,show k+i.val < 2*k by omega]
    · simp [σ,show ¬ 2*k < k by omega]
    intro i
    simp [σ,show ¬2*k+1+i.val < k by omega,show ¬2*k+1+i.val < 2*k by omega,
      show 2*k+1+i.val ≠ 2*k by omega]

end Erasure.Latin

#print axioms Erasure.Latin.latin_iff
#print axioms Erasure.Latin.gate_iff
#print axioms Erasure.Latin.disj_iff
#print axioms Erasure.Latin.wires
