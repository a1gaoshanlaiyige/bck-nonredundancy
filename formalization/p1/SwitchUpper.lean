import GeneralUpper
import SwitchTransfer

/-!
# An unconditional upper bound for the switched predicate R₁

Combine extraction with the general (not the complete-link) estimate
for relative P₁. Switch labels and payload labels use one common pool
of n bits, with no restriction on repetitions or coincidences.
-/

namespace P1.Transfer

variable {n t : Nat}

theorem cube {U : Nat} (h : Switched n t)
    (bound : ∀ k, Relative n k → k^3 ≤ U * n^4) :
    (t - n*(n+1)/2)^3 ≤ U * n^7 := by
  obtain ⟨k,hk,ht⟩ := extract h
  calc
    (t - n*(n+1)/2)^3 ≤ (n*k)^3 :=
      Nat.pow_le_pow_left (by omega) _
    _ = n^3 * k^3 := Nat.mul_pow _ _ _
    _ ≤ n^3 * (U * n^4) := Nat.mul_le_mul_left _ (bound k hk)
    _ = U * n^7 := by grind

theorem switch_upper (h : Switched n t) :
    (t - n*(n+1)/2)^3 ≤ 2048 * 81^(n.log2.log2+1) * n^7 :=
  cube h (fun _ => General.upper)

theorem switch_upper_log (h : Switched n t) :
    (t - n*(n+1)/2)^3 ≤ 2^18 * (n.log2+1)^7 * n^7 :=
  cube h (fun _ => General.upper_log)

/-- With no subtraction or truncated difference, the same exponent
    7/3 is visible up to a power of the binary logarithm. -/
theorem switch_plain (h : Switched n t) :
    t^3 ≤ 2^21 * (n.log2+1)^7 * n^7 := by
  have h₀ : n*(n+1)/2 ≤ n^2 := by
    rw [Nat.pow_two, Nat.mul_succ]
    have hm : n ≤ n*n := by
      cases n with
      | zero => exact Nat.le_refl _
      | succ a => rw [Nat.mul_succ]; omega
    omega
  by_cases ht : t ≤ 2*n^2
  · have h₁ : n^6 ≤ n^7 := by
      by_cases hz : n=0
      · simp [hz]
      · exact Nat.pow_le_pow_right (by omega) (by decide)
    have h₂ : 1 ≤ (n.log2+1)^7 := Nat.one_le_pow _ _ (by omega)
    calc
      t^3 ≤ (2*n^2)^3 := Nat.pow_le_pow_left ht _
      _ = 8*n^6 := by grind
      _ ≤ 2^21 * (n.log2+1)^7 * n^7 := Nat.mul_le_mul (by omega) h₁
  · calc
      t^3 ≤ (2*(t - n*(n+1)/2))^3 := Nat.pow_le_pow_left (by omega) _
      _ = 2^3 * (t - n*(n+1)/2)^3 := Nat.mul_pow _ _ _
      _ ≤ 2^3 * (2^18 * (n.log2+1)^7 * n^7) :=
        Nat.mul_le_mul_left _ (switch_upper_log h)
      _ = 2^21 * (n.log2+1)^7 * n^7 := by simp only [←Nat.mul_assoc]

end P1.Transfer

#print axioms P1.Transfer.cube
#print axioms P1.Transfer.switch_upper
#print axioms P1.Transfer.switch_upper_log
#print axioms P1.Transfer.switch_plain
