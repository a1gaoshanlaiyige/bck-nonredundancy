import LatinLower

/-!
# A linear-size private family in every dimension

For n ≥ 2 use a shared variable z and n−1 variables along a path.
The first test forces z = 0 and the first path bit = 1. When n is odd
force the last bit to 1 as well; when n is even close the path to an
odd cycle. Each missed edge is obtained by reversing the alternation
on its far side. Each row can use its own mode.
-/

namespace Erasure.Star
open Latin
variable {n t : Nat}

private def alt (n i x : Nat) : Bool :=
  if x = 0 then decide (i = 0 ∧ n % 2 = 0)
  else if i = 0 ∧ n % 2 = 0 then false
  else if x ≤ i then decide (x % 2 = 1) else decide (x % 2 = 0)

private theorem first (i : Nat) :
    one (alt n i 0) (alt n i 0) (alt n i 1) ↔ 0 ≠ i := by
  by_cases hi : i = 0
  · subst i
    by_cases h : n % 2 = 0 <;> simp [one,alt,h]
  simp [one,alt,hi,show 1 ≤ i by omega,Ne.symm hi]

private theorem step (i j : Nat) (hj : 0 < j) :
    one (alt n i 0) (alt n i j) (alt n i (j+1)) ↔ j ≠ i := by
  by_cases a : i = 0 ∧ n % 2 = 0
  · simp [one,alt,a,show j ≠ 0 by omega]
  simp only [one,alt,ite_true,show j ≠ 0 by omega,ite_false,a,Nat.succ_ne_zero,decide_false,
    Bool.toNat_false,Nat.zero_add]
  by_cases b : j % 2 = 1
  · have c : (j+1)%2 = 0 := by omega
    split <;> split <;> simp [b,c] <;> omega
  have c : (j+1)%2 ≠ 0 := by omega
  split <;> split <;> simp [show j % 2 = 0 by omega,show (j+1)%2 = 1 by omega] <;> omega

private theorem last (hn : 2 ≤ n) (i : Nat) (hi : i < n) :
    one (alt n i 0) (alt n i (if n%2 = 0 then 1 else 0)) (alt n i (n-1)) ↔ n-1 ≠ i := by
  by_cases h : n % 2 = 0
  · have odd : (n-1)%2 = 1 := by omega
    by_cases a : i = 0
    · subst i; simp [one,alt,h,show n-1 ≠ 0 by omega]
    have p : 1 ≤ i := by omega
    simp [one,alt,h,a,p,show n-1 ≠ 0 by omega,odd]
    omega
  have even : (n-1)%2 = 0 := by omega
  simp [one,alt,h,show n-1 ≠ 0 by omega,even]
  omega

theorem linear_lower (m : Fin t → Mode) (small : t ≤ n) : Private n t m := by
  by_cases zero : t = 0
  · subst t
    exact ⟨Fin.elim0,fun i => i.elim0⟩
  let z : Fin n := ⟨0,by omega⟩
  by_cases one : n = 1
  · refine ⟨fun j => latin z z z (m j),fun i => ⟨fun _ => false,?_⟩⟩
    intro j
    exact ⟨fun e => False.elim (contradiction _ _ _ e),fun e => by omega⟩
  have hn : 2 ≤ n := by omega
  let a : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨if n%2 = 0 then 1 else 0,by split <;> omega⟩
  let w : Fin n := ⟨n-1,by omega⟩
  let f (j : Fin t) :=
    if j.val = 0 then latin z z a (m j)
    else if g : j.val+1 < n then
      latin z (Fin.castLE small j) ⟨j.val+1,g⟩ (m j)
    else latin z c w (m j)
  refine ⟨f,fun i => ⟨fun x => alt n i.val x.val,?_⟩⟩
  intro j
  unfold f
  split
  · rw [latin_iff]
    exact (first i.val).trans (by omega)
  split
  · rw [latin_iff]
    exact (step i.val j.val (by omega)).trans (by omega)
  rw [latin_iff]
  exact (last hn i.val (by omega)).trans (by omega)

end Erasure.Star

#print axioms Erasure.Star.linear_lower
