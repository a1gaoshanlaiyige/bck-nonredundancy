import LatinLower

/-!
# Exact ordered length for mixtures of ordinary eight-bit erasures

For n ≥ 3 let k = floor((n−1)/2) and h = n−2k−1 ∈ {0,1}.
Use k Latin tests, a gate, h extra wire tests, k choose 2 pair
tests, k single tests and one final contradiction. Each successive
test has a rejecting assignment accepted by its predecessors. No
assignment is required to satisfy the tests *after* its own index.

At n = 0, 1, 2 the maximum is n. The theorem concerns ordered
chains: this construction is not a private witness family.
-/

namespace Erasure
namespace Latin
open P1 (evaluate)
open Anchor

variable {n k h t : Nat}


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

namespace Wires

variable (w : Wires n k h)

def Open (σ : Assign n) := ∀ i, one (σ (w.a i)) (σ (w.b i)) (σ w.z)

def Legal (σ : Assign n) := σ w.z = false ∧ ∀ i, σ (w.b i) = !(σ (w.a i))

def Wired (σ : Assign n) := w.Legal σ ∧ ∀ i, σ (w.extra i) = false

def Lone (σ : Assign n) :=
  w.Wired σ ∧ ∀ i j, i < j → σ (w.a i) = true ∨ σ (w.a j) = true

def Done (σ : Assign n) := w.Wired σ ∧ ∀ i, σ (w.a i) = true

theorem choice (f : Fin k → Bool) : ∃ σ, w.Wired σ ∧ ∀ i, σ (w.a i) = f i := by
  obtain ⟨σ,ha,hb,hz,he⟩ := w.assign f (fun i => !(f i)) false (fun _ => false)
  exact ⟨σ,⟨⟨hz,fun i => by rw [ha,hb]⟩,he⟩,ha⟩

theorem initial : Segment k (fun _ => True) w.Open := by
  refine ⟨fun i => latin (w.a i) (w.b i) w.z,?_,?_⟩
  · intro i
    obtain ⟨σ,ha,hb,hz,_⟩ :=
      w.assign (fun j => decide (j ≠ i)) (fun _ => false) false (fun _ => false)
    refine ⟨σ,trivial,?_,?_⟩
    · intro m
      rw [latin_iff,ha,hb,hz]
      simp [one]
    intro j hj m
    rw [latin_iff,ha,hb,hz]
    simp [one,show j ≠ i by omega]
  exact fun _ h => ⟨trivial,fun _ _ => (latin_iff _ _ _ _ _).mpr (h _)⟩

theorem setZero (i₀ : Fin k) : Segment 1 w.Open w.Legal := by
  apply Segment.single (gate (w.a i₀) (w.b i₀) w.z)
  · obtain ⟨σ,ha,hb,hz,_⟩ :=
      w.assign (fun _ => false) (fun _ => false) true (fun _ => false)
    refine ⟨σ,?_,?_⟩
    · intro i
      rw [ha,hb,hz]
      unfold one
      decide
    exact fun m h => by have := ((gate_iff _ _ _ _ m).mp h).1; simp [hz] at this
  intro σ hs
  refine ⟨?_,fun _ => (gate_iff _ _ _ _ _).mpr ⟨hs.1,hs.2 i₀⟩⟩
  intro j
  rw [hs.1,hs.2]
  exact bit_pair _

/-- For even n the one unused label gives one extra test by replacing
    z in the first Latin equation. That test is falsified by setting
    just this extra label to true on an otherwise legal assignment. -/
theorem padding (i₀ : Fin k) : Segment h w.Legal w.Wired := by
  refine ⟨fun i => latin (w.a i₀) (w.b i₀) (w.extra i),?_,?_⟩
  · intro i
    obtain ⟨σ,ha,hb,hz,he⟩ :=
      w.assign (fun _ => true) (fun _ => false) false (fun j => decide (j = i))
    refine ⟨σ,⟨hz,fun j => by rw [ha,hb]; rfl⟩,?_,?_⟩
    · intro m
      rw [latin_iff,ha,hb,he]
      simp [one]
    intro j hj m
    rw [latin_iff,ha,hb,he]
    simp [one,show j ≠ i by omega]
  intro σ hs
  refine ⟨hs.1,?_⟩
  intro j m
  rw [latin_iff,hs.2,hs.1.2]
  exact bit_pair _

theorem pairs_step : Segment (bin k) w.Wired w.Lone := by
  obtain ⟨p,hp,hin⟩ := pairs k
  refine ⟨fun i => disj (w.a (p i).1) (w.a (p i).2)
    (w.b (p i).1) (w.b (p i).2) w.z,?_,?_⟩
  · intro i
    obtain ⟨σ,hw,ha⟩ := w.choice (fun j => decide (j ≠ (p i).1 ∧ j ≠ (p i).2))
    refine ⟨σ,?_,?_,?_⟩
    · exact hw
    · intro m
      rw [disj_iff _ _ _ _ _ σ m hw.1.1 (hw.1.2 _) (hw.1.2 _),ha,ha]
      simp
    intro j hj m
    rw [disj_iff _ _ _ _ _ σ m hw.1.1 (hw.1.2 _) (hw.1.2 _),ha,ha]
    simp only [decide_eq_true_eq]
    have hi := hp i
    have hj' := hp j
    have ne : (p j).1 ≠ (p i).1 ∨ (p j).2 ≠ (p i).2 := by
      apply Classical.byContradiction
      intro hn
      have h₁ : (p j).1 = (p i).1 := Classical.byContradiction (fun h => hn (Or.inl h))
      have h₂ : (p j).2 = (p i).2 := Classical.byContradiction (fun h => hn (Or.inr h))
      have := hin j i (Prod.ext h₁ h₂)
      omega
    omega
  intro σ hs
  refine ⟨hs.1,?_⟩
  intro i m
  rw [disj_iff _ _ _ _ _ σ m hs.1.1.1 (hs.1.1.2 _) (hs.1.1.2 _)]
  exact hs.2 _ _ (hp i)

theorem singles : Segment k w.Lone w.Done := by
  refine ⟨fun i => latin (w.a i) w.z w.z,?_,?_⟩
  · intro i
    obtain ⟨σ,hw,ha⟩ := w.choice (fun j => decide (j ≠ i))
    refine ⟨σ,⟨hw,?_⟩,?_,?_⟩
    · intro j k hj
      rw [ha,ha]
      simp only [decide_eq_true_eq]
      omega
    · intro m
      rw [latin_iff,ha,hw.1.1]
      simp [one]
    intro j hj m
    rw [latin_iff,ha,hw.1.1]
    simp [one,show j ≠ i by omega]
  intro σ h
  refine ⟨⟨h.1,fun i _ _ => Or.inl (h.2 i)⟩,?_⟩
  intro i m
  rw [latin_iff,h.2,h.1.1.1]
  unfold one
  decide

theorem final_step : Segment 1 w.Done (fun _ => False) := by
  apply Segment.single (latin w.z w.z w.z)
  · obtain ⟨σ,hw,ha⟩ := w.choice (fun _ => true)
    exact ⟨σ,⟨hw,ha⟩,fun m => contradiction w.z σ m⟩
  exact fun _ h => False.elim h

include w in
theorem join_all (i₀ : Fin k) :
    Segment (k+1+h+bin k+k+1) (fun _ : Assign n => True) (fun _ => False) :=
  ((((w.initial.trans (w.setZero i₀)).trans (w.padding i₀)).trans
    w.pairs_step).trans w.singles).trans w.final_step

end Wires

theorem all_lengths (n : Nat) :
    Segment (maximum n) (fun _ : Assign n => True) (fun _ => False) := by
  by_cases hn : n < 3
  · rw [maximum,if_pos hn]
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl|rfl|rfl
    · exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ h => False.elim h⟩
    · exact Segment.single (latin 0 0 0)
        ⟨fun _ => false,trivial,fun _ => contradiction _ _ _⟩ (fun _ h => False.elim h)
    let P : Guard 2 := fun σ => σ 0 = true ∧ σ 1 = false
    have init : Segment 1 (fun _ => True) P := by
      apply Segment.single (latin 0 1 1)
      · exact ⟨fun _ => false,trivial,fun m h => by
          have h' := (latin_iff _ _ _ _ m).mp h
          simp [one] at h'⟩
      intro σ h
      refine ⟨trivial,?_⟩
      intro m
      rw [latin_iff,h.1,h.2]
      exact bit_pair true
    have fin : Segment 1 P (fun _ => False) :=
      Segment.single (latin 0 0 0)
        ⟨fun i => decide (i = 0),⟨rfl,rfl⟩,fun _ => contradiction _ _ _⟩
        (fun _ h => False.elim h)
    exact init.trans fin
  let k := width n
  let h := n - (2*k+1)
  have pay : 2*k+1+h = n := by unfold h k width; omega
  have hk : 0 < k := by unfold k width; omega
  have length : maximum n = k+1+h+bin k+k+1 := by
    rw [maximum,if_neg hn]
    change n+1+bin k = _
    omega
  rw [length]
  exact (wires (Nat.le_of_eq pay)).join_all ⟨0,hk⟩

end Latin

variable {n t : Nat}

theorem attain (m : Fin (maximum n) → Mode) : Chain n (maximum n) m :=
  (Latin.all_lengths n).chain m

/-- The exact ordered spectrum, including the empty chain and arbitrary
    changes of mode from one index to the next. -/
theorem ordered_iff (m : Fin t → Mode) : Chain n t m ↔ t ≤ maximum n := by
  refine ⟨Chain.exact_upper,?_⟩
  intro hl
  obtain ⟨f,hf,_⟩ := Latin.all_lengths n
  let e : Fin t → Fin (maximum n) := Fin.castLE hl
  refine ⟨fun i => f (e i) (m i),?_⟩
  intro i
  obtain ⟨σ,_,miss,prior⟩ := hf (e i)
  exact ⟨σ,miss _,fun j hj => prior (e j) hj (m j)⟩

end Erasure

#print axioms Erasure.Latin.all_lengths
#print axioms Erasure.attain
#print axioms Erasure.ordered_iff
