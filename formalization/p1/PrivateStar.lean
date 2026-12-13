import LatinLower

/-!
# Ordinary private witnesses on a star

The same Fin n supplies every label, with no constants. There are
k pairs of arms and h extra labels, plus a common centre. Any modes
are allowed on the first k choose 2 + h tests. One further test is
possible by this construction when at most h+1 of the prescribed
modes exclude the identity after removing its (3,3)-entry (P1).

This file only proves sufficiency in the ordinary private problem.
Nothing in this construction relies on the order of the constraints.
-/

namespace Erasure.Star

open Latin Anchor
open P1 (Eight Word evaluate)
variable {n k h g t : Nat}

/-- The first erasure with no restoration of the deleted identity. -/
def isP1 (m : Mode) : Bool := !m.eraseZero && !m.restore

def countP1 (m : Fin t → Mode) : Nat :=
  ((List.finRange t).filter fun i => isP1 (m i)).length

private theorem route {r h : Nat} (m : Fin t → Mode)
    (ht : t = r+h) (hc : countP1 m ≤ h) :
    ∃ f : Fin t → Fin (r+h), (∀ i j, f i = f j → i = j) ∧
      ∀ i, (f i).val < r → isP1 (m i) = false := by
  let L := List.finRange t
  let p := fun i => !isP1 (m i)
  let before := L.filter p
  let after := L.filter (fun i => !p i)
  let A := before ++ after
  have perm : A.Perm L := List.filter_append_perm p L
  have len : A.length = t := by simpa only [L,List.length_finRange] using perm.length_eq
  have size : r ≤ before.length := by
    have h₁ : after.length = countP1 m := by simp [after,L,p,countP1]
    have h₂ : A.length = before.length + after.length := List.length_append
    omega
  have psel (i : Fin t) : ∃ j : Fin A.length, A.get j = i :=
    List.mem_iff_get.mp (perm.mem_iff.mpr (List.mem_finRange i))
  let u := fun i => Classical.choose (psel i)
  have hu (i : Fin t) : A.get (u i) = i := Classical.choose_spec (psel i)
  refine ⟨fun i => ⟨(u i).val,by have := (u i).isLt; omega⟩,?_,?_⟩
  · intro i j heq
    have h₁ : u i = u j := Fin.ext (congrArg (@Fin.val (r+h)) heq)
    exact (hu i).symm.trans ((congrArg A.get h₁).trans (hu j))
  intro i hi
  have small : (u i).val < before.length := Nat.lt_of_lt_of_le hi size
  have h₁ : A[(u i).val] = i := hu i
  unfold A at h₁
  rw [List.getElem_append_left small] at h₁
  have hm : i ∈ before := h₁ ▸ List.getElem_mem small
  have hp : p i = true := (List.mem_filter.mp hm).2
  simpa [p] using hp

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

set_option synthInstance.maxSize 2048 in
local instance : DecidableEq Word := inferInstance

private theorem top_disj {D : Type} {a b c d z : D} (σ : D → Bool) (m : Mode)
    (ha : σ a = false) (hb : σ b = false) (hc : σ c = false)
    (hd : σ d = false) (hz : σ z = true) :
    accepts m (evaluate σ (disj a b c d z m)) ↔ isP1 m = false := by
  rcases m with ⟨e,r⟩
  cases e <;> cases r <;>
    simp only [disj,base,accepts,P2.transpose23,if_true,if_false,Bool.false_eq_true,
      evaluate,ha,hb,hc,hd,hz] <;> decide

private theorem split_ne {p q : Nat} (i : Fin p) (j : Fin q) :
    Fin.natAdd p j ≠ Fin.castAdd q i := by
  intro he
  have h : p + j.val = i.val := congrArg Fin.val he
  omega

private theorem same_l {p q : Nat} (i j : Fin p) :
    Fin.castAdd q j ≠ Fin.castAdd q i ↔ j ≠ i :=
  ⟨fun h e => h (congrArg _ e),fun h e => h (Fin.ext (congrArg (@Fin.val (p+q)) e))⟩

private theorem same_r {p q : Nat} (i j : Fin q) :
    Fin.natAdd p j ≠ Fin.natAdd p i ↔ j ≠ i := by
  refine ⟨fun h e => h (congrArg _ e),fun h e => ?_⟩
  have hl : p + j.val = p + i.val := congrArg Fin.val e
  omega

private theorem pack (w : Wires n k h) (a₀ : Fin k) (hg : g ≤ 1) :
    ∃ f : Fin (bin k + (h+g)) → TestFamily n,
      ∀ i, ∃ σ, ∀ j m, (g = 0 ∨ bin k ≤ j.val ∨ isP1 m = false) →
        (accepts m (evaluate σ (f j m)) ↔ j ≠ i) := by
  obtain ⟨p,hp,hin⟩ := pairs k
  let d : Fin (bin k) → TestFamily n :=
    fun i => disj (w.a (p i).1) (w.a (p i).2) (w.b (p i).1) (w.b (p i).2) w.z
  let l : Fin h → TestFamily n := fun i => latin (w.a a₀) (w.b a₀) (w.extra i)
  let b : Fin g → TestFamily n := fun _ => gate (w.a a₀) (w.b a₀) w.z
  refine ⟨Fin.addCases d (Fin.addCases l b),?_⟩
  intro i
  induction i using Fin.addCases with
  | left i =>
    let bit := fun j => decide (j ≠ (p i).1 ∧ j ≠ (p i).2)
    obtain ⟨σ,ha,hb,hz,he⟩ := w.assign bit (fun j => !bit j) false (fun _ => false)
    have comp (j : Fin k) : σ (w.b j) = !(σ (w.a j)) := by rw [ha,hb]
    refine ⟨σ,?_⟩
    intro j
    induction j using Fin.addCases with
    | left j =>
      intro m _
      simp only [Fin.addCases_left]
      unfold d
      rw [disj_iff _ _ _ _ _ σ m hz (comp _) (comp _),ha,ha]
      simp only [bit,decide_eq_true_eq,same_l]
      constructor
      · intro h hij
        subst j
        simp at h
      · intro h
        have hi := hp i
        have hj := hp j
        have ne : (p j).1 ≠ (p i).1 ∨ (p j).2 ≠ (p i).2 := by
          apply Classical.byContradiction
          intro hn
          have h₁ : (p j).1 = (p i).1 := Classical.byContradiction (fun h => hn (Or.inl h))
          have h₂ : (p j).2 = (p i).2 := Classical.byContradiction (fun h => hn (Or.inr h))
          have := hin j i (Prod.ext h₁ h₂)
          omega
        omega
    | right j =>
      intro m _
      simp only [Fin.addCases_right]
      refine iff_of_true ?_ (split_ne i j)
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left]
        unfold l
        rw [latin_iff,he,comp]
        exact bit_pair _
      | right j =>
        simp only [Fin.addCases_right]
        exact (gate_iff _ _ _ _ m).mpr ⟨hz,comp a₀⟩
  | right i =>
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨σ,ha,hb,hz,he⟩ := w.assign (fun _ => true) (fun _ => false)
        false (fun j => decide (j = i))
      have comp (j : Fin k) : σ (w.b j) = !(σ (w.a j)) := by rw [ha,hb]; rfl
      refine ⟨σ,?_⟩
      intro j
      induction j using Fin.addCases with
      | left j =>
        intro m _
        simp only [Fin.addCases_left]
        refine iff_of_true ?_ (Ne.symm (split_ne _ _))
        unfold d
        rw [disj_iff _ _ _ _ _ σ m hz (comp _) (comp _)]
        exact Or.inl (ha _)
      | right j =>
        intro m _
        simp only [Fin.addCases_right,same_r]
        induction j using Fin.addCases with
        | left j =>
          simp only [Fin.addCases_left,same_l]
          unfold l
          rw [latin_iff,ha,hb,he]
          by_cases e : j = i <;> simp [e,one]
        | right j =>
          simp only [Fin.addCases_right]
          refine iff_of_true ?_ (split_ne _ _)
          exact (gate_iff _ _ _ _ m).mpr ⟨hz,comp a₀⟩
    | right i =>
      obtain ⟨σ,ha,hb,hz,he⟩ :=
        w.assign (fun _ => false) (fun _ => false) true (fun _ => true)
      refine ⟨σ,?_⟩
      intro j
      induction j using Fin.addCases with
      | left j =>
        intro m ok
        simp only [Fin.addCases_left]
        refine iff_of_true ?_ (Ne.symm (split_ne _ _))
        unfold d
        rw [top_disj σ m (ha _) (ha _) (hb _) (hb _) hz]
        rcases ok with bad|bad|ok
        · have := i.isLt; omega
        · exact False.elim (Nat.not_le.mpr j.isLt bad)
        · exact ok
      | right j =>
        intro m _
        simp only [Fin.addCases_right,same_r]
        induction j using Fin.addCases with
        | left j =>
          simp only [Fin.addCases_left]
          refine iff_of_true ?_ (Ne.symm (split_ne _ _))
          unfold l
          rw [latin_iff,ha,hb,he]
          unfold one
          decide
        | right j =>
          simp only [Fin.addCases_right,same_r]
          unfold b
          rw [gate_iff,hz]
          have same : j = i := by omega
          simp [same]

private theorem take (w : Wires n k h) (a₀ : Fin k) (hg : g ≤ 1)
    (m : Fin t → Mode) (u : Fin t → Fin (bin k+(h+g)))
    (inj : ∀ i j, u i = u j → i = j)
    (legal : ∀ i, g = 0 ∨ bin k ≤ (u i).val ∨ isP1 (m i) = false) :
    Private n t m := by
  obtain ⟨f,hf⟩ := pack w a₀ hg
  refine ⟨fun i => f (u i) (m i),fun i => ?_⟩
  obtain ⟨σ,hσ⟩ := hf (u i)
  refine ⟨σ,fun j => ?_⟩
  rw [hσ (u j) (m j) (legal j)]
  exact ⟨fun ne e => ne (congrArg u e),fun ne e => ne (inj j i e)⟩

/-- All orders and modes. One centre, k pairs, and h additional labels,
    on a single variable budget. In particular h need not be bounded. -/
theorem attain (m : Fin t → Mode) (hk : 0 < k) (pay : 2*k+1+h ≤ n)
    (size : t ≤ bin k+h ∨ t = bin k+h+1 ∧ countP1 m ≤ h+1) :
    Private n t m := by
  rcases size with short|⟨total,few⟩
  · refine take (g := 0) (wires pay) ⟨0,hk⟩ (by decide) m
      (Fin.castLE short) ?_ (fun _ => Or.inl rfl)
    intro i j he
    exact Fin.ext (congrArg (@Fin.val (bin k+h)) he)
  obtain ⟨u,hu,ok⟩ := route (r := bin k) m (by omega) few
  refine take (g := 1) (wires pay) ⟨0,hk⟩ (by decide) m u hu ?_
  intro i
  rcases Nat.lt_or_ge (u i).val (bin k) with hl | hr
  · exact Or.inr (Or.inr (ok i hl))
  · exact Or.inr (Or.inl hr)

/-- Specialization to k = floor((n-1)/2), h equal to zero or one.
    This is the lower, not the upper, half of the private spectrum. -/
theorem lower {n t : Nat} (hn : 3 ≤ n) (m : Fin t → Mode)
    (size : let k := width n; let h := n-(2*k+1)
            t ≤ bin k+h ∨ t = bin k+h+1 ∧ countP1 m ≤ h+1) :
    Private n t m := by
  apply attain (k := width n) (h := n-(2*width n+1)) m _ _ size <;>
    unfold width <;> omega

end Erasure.Star

#print axioms Erasure.Star.attain
#print axioms Erasure.Star.lower
