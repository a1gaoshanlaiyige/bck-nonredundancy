import Counts

/-!
# Arbitrarily large unconditional P₁ and R₁ instances

We use only Euclid's argument and arithmetic modulo a prime. No distribution
theorem on primes is invoked. Thus the power comparisons below are for
arbitrarily large input sizes, not an estimate for every large size.
-/

namespace P1

/-- Positive prime, stated by its natural divisors. -/
def Prime (p : Nat) := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

private theorem prime_factor (n : Nat) (hn : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases ha : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
    · obtain ⟨d, hd, h₁, h₂⟩ := ha
      have hk : 0 < n := by omega
      have hv := Nat.pos_of_dvd_of_pos hd hk
      have hu := Nat.le_of_dvd hk hd
      obtain ⟨p, hp, he⟩ := ih d (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans he hd⟩
    · refine ⟨n, ⟨hn, ?_⟩, Nat.dvd_refl n⟩
      intro d hd
      by_cases e : d = 1
      · exact Or.inl e
      · exact Or.inr (Decidable.byContradiction fun en => ha ⟨d, hd, e, en⟩)

private def fact : Nat → Nat
  | 0 => 1
  | m+1 => fact m * (m+1)

private theorem fact_pos (m : Nat) : 0 < fact m := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ m ih => exact Nat.mul_pos ih (Nat.zero_lt_succ m)

private theorem dvd_fact {p n : Nat} (hp : 0 < p) (h : p ≤ n) : p ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fact]
    by_cases e : p = n+1
    · subst p
      exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

theorem large_prime (L : Nat) : ∃ p, Prime p ∧ L < p := by
  have hh := fact_pos L
  obtain ⟨p, hp, he⟩ := prime_factor (fact L + 1) (by omega)
  refine ⟨p, hp, ?_⟩
  have hs := hp.1
  by_cases h : p ≤ L
  · have hd := dvd_fact (p := p) (by omega) h
    have h₁ := Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right hd).mpr he)
    omega
  · omega

theorem fin_product_zero {p : Nat} [NeZero p] (hp : Prime p)
    {x y : Fin p} (he : x * y = 0) : x = 0 ∨ y = 0 := by
  have hv := congrArg Fin.val he
  rw [Fin.val_mul, Fin.val_zero] at hv
  have hd := Nat.dvd_of_mod_eq_zero hv
  have hg := Nat.gcd_dvd_right p x.val
  rcases hp.2 (Nat.gcd p x.val) (Nat.gcd_dvd_left _ _) with h | h
  · have hm : Nat.Coprime p x.val := h
    have ha := Nat.eq_zero_of_dvd_of_lt (hm.dvd_of_dvd_mul_left hd) y.isLt
    exact Or.inr (Fin.ext ha)
  · rw [h] at hg
    exact Or.inl (Fin.ext (Nat.eq_zero_of_dvd_of_lt hg x.isLt))

private theorem subzero {K : Type} [Lean.Grind.CommRing K] {x y : K} (e : x - y = 0) : x = y := by
  grind

/-- The same four-variable test, now uniformly for every prime above 2. -/
theorem prime_sidon {p : Nat} [NeZero p] (hp : Prime p) (h : 2 < p) :
    Sidon (Fin p) := by
  have h₂ : (2 : Fin p) ≠ 0 := by
    intro he
    have hm := congrArg Fin.val he
    change 2 % p = 0 at hm
    rw [Nat.mod_eq_of_lt h] at hm
    omega
  intro a b c d hs ht
  have hzero : 2 * (a-c) * (a-d) = 0 := by grind
  rcases fin_product_zero hp hzero with hz | hz
  · rcases fin_product_zero hp hz with hbad | e
    · exact (h₂ hbad).elim
    · exact Or.inl (subzero e)
  · exact Or.inr (subzero hz)

theorem prime_examples {p : Nat} (hp : Prime p) (h : 2 < p) :
    Relative (4*p^4+4*p^3) (p^5) ∧
    Switched (4*p^4+4*p^3+p^4) (p^9) := by
  have hpos : 0 < p := by omega
  letI : NeZero p := ⟨by omega⟩
  have hrel := counts (prime_sidon hp h) (Code.fin p) hpos
  refine ⟨hrel, ?_⟩
  rw [show (9:Nat) = 5+4 from rfl, Nat.pow_add]
  exact switches hrel (p^4) (Nat.pow_pos hpos)

private theorem outrun {p n a b d C : Nat}
    (h₀ : 0 < p) (h₁ : n ≤ 9*p^4) (h₂ : C*9^a < p)
    (h₃ : 4*a < d*b) : C*n^a < (p^d)^b := by
  calc
    C*n^a ≤ C*(9*p^4)^a := Nat.mul_le_mul_left C (Nat.pow_le_pow_left h₁ a)
    _ = (C*9^a)*p^(4*a) := by rw [Nat.mul_pow, Nat.pow_mul, Nat.mul_assoc]
    _ < p*p^(4*a) := Nat.mul_lt_mul_of_pos_right h₂ (Nat.pow_pos h₀)
    _ = p^(4*a+1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ p^(d*b) := Nat.pow_le_pow_right h₀ h₃
    _ = (p^d)^b := Nat.pow_mul _ _ _

/-- The exponent a/b is strictly below 5/4, and u/v below 9/4.
    The same prime gives both violations of the proposed power bounds. -/
theorem beat_powers (a b u v C L : Nat) (h : 4*a < 5*b) (h' : 4*u < 9*v) :
    ∃ n t n' t' : Nat, L < n ∧ L < n' ∧
      Relative n t ∧ Ordinary n t ∧ Switched n' t' ∧
      C*n^a < t^b ∧ C*n'^u < t'^v := by
  obtain ⟨p, hp, hb⟩ := large_prime (2 + L + C*9^a + C*9^u)
  have hl : 2 < p := by omega
  have h₀ : 0 < p := by omega
  have hh : p ≤ p^4 := Nat.le_pow (by decide)
  have he : p^3 ≤ p^4 := Nat.pow_le_pow_right h₀ (by decide)
  obtain ⟨hrel, hsw⟩ := prime_examples hp hl
  exact ⟨_, _, _, _, by omega, by omega, hrel, ordinary hrel, hsw,
    outrun h₀ (by omega) (by omega) h, outrun h₀ (by omega) (by omega) h'⟩

/-- Leading constants along arbitrarily large sizes. D can be taken as
    large as desired. The bounds on the two variable budgets tend to
    4p⁴ and (36/5)p⁴; the clause counts are p⁵ and at least (16/5)p⁹.
    Both inequalities are exact integer comparisons. -/
theorem large_examples (D L : Nat) (hD : 0 < D) :
    ∃ p n s : Nat, Prime p ∧ L < p ∧ L < n ∧
      Relative n (p^5) ∧ Ordinary n (p^5) ∧ Switched (n+s) (p^5*s) ∧
      D*n ≤ (4*D+4)*p^4 ∧ 5*D*(n+s) ≤ (36*D+25)*p^4 ∧
      16*p^9 ≤ 5*(p^5*s) := by
  obtain ⟨p, hp, hb⟩ := large_prime (2+L+D)
  have h₀ : 0 < p := by omega
  have hh : p ≤ p^4 := Nat.le_pow (by decide)
  have h₁ : D*p^3 ≤ p^4 := by
    rw [Nat.pow_succ p 3, Nat.mul_comm (p^3)]
    exact Nat.mul_le_mul_right _ (by omega)
  let n := 4*p^4+4*p^3
  let s := (16*p^4)/5+1
  have hv : D*n ≤ (4*D+4)*p^4 := by
    simp only [n, Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm D 4]
    omega
  have hs : 5*s ≤ 16*p^4+5 := by omega
  have hl : 16*p^4 ≤ 5*s := by omega
  have hw : 5*D*(n+s) ≤ (36*D+25)*p^4 := by
    have h₂ := Nat.mul_le_mul_left D hs
    rw [Nat.mul_left_comm D 5, Nat.mul_add D (16*p^4) 5, Nat.mul_left_comm D 16, Nat.mul_comm D 5] at h₂
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc 36]
    rw [Nat.mul_add D, Nat.mul_add 5]
    rw [Nat.add_mul, Nat.mul_assoc 4] at hv
    omega
  have hu : 16*p^9 ≤ 5*(p^5*s) := by
    rw [show (9:Nat) = 5+4 from rfl, Nat.pow_add, Nat.mul_left_comm 16, Nat.mul_left_comm 5]
    exact Nat.mul_le_mul_left _ hl
  have hr := (prime_examples hp (by omega)).1
  exact ⟨p, n, s, hp, by omega, by omega, hr, ordinary hr,
    switches hr s (Nat.pow_pos h₀), hv, hw, hu⟩

#print axioms large_examples
#print axioms large_prime
#print axioms prime_sidon
#print axioms prime_examples
#print axioms beat_powers

end P1
