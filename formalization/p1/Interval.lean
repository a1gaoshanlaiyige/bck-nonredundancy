import Primes

/-!
# An elementary bounded-ratio prime interval

A weak prime interval is enough for a uniform power-law lower bound.
We give a self-contained proof using common multiples and Pascal's rule,
so that the Lean development does not rely on a prime-distribution axiom.
-/

namespace P1.Interval

private def bin : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => bin n k + bin n (k+1)

private theorem weight (n k : Nat) :
    (k+1) * bin (n+1) (k+1) = (n+1) * bin n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [bin]
  | succ n ih =>
    cases k with
    | zero =>
      rw [bin]
      have hh := ih 0
      simp only [bin, Nat.zero_add, Nat.one_mul, Nat.mul_one] at *
      omega
    | succ k =>
      rw [bin, bin]
      have h := ih k
      have g := ih (k+1)
      rw [bin] at h g
      grind

private theorem positive {n i : Nat} (h : i ≤ n) : 0 < bin n i := by
  induction n generalizing i with
  | zero =>
    have e : i = 0 := by omega
    rw [e, bin]
    decide
  | succ n ih =>
    cases i with
    | zero => simp [bin]
    | succ i =>
      rw [bin]
      have := ih (i := i) (by omega)
      omega

private theorem upper (n i : Nat) : bin (n+1) i ≤ 2^n := by
  induction n generalizing i with
  | zero => cases i with
    | zero => decide
    | succ i => cases i <;> simp [bin]
  | succ n ih =>
    cases i with
    | zero =>
      rw [bin]
      exact Nat.two_pow_pos _
    | succ i =>
      rw [bin, Nat.pow_succ]
      have := ih i
      have := ih (i+1)
      omega

private def Common (N M : Nat) := ∀ k, 0 < k → k ≤ N → k ∣ M

/-- A period mod k after multiplication by all denominators up to j.
    Pascal reduces the offset until only a positive weight remains. -/
private theorem propagate {M j : Nat} (hm : Common j M)
    (k r i : Nat) (hr : r < i) (hi : i ≤ j) : k ∣ M * bin (k+r) i := by
  induction r generalizing i with
  | zero =>
    cases i with
    | zero => omega
    | succ i =>
      obtain ⟨u, hu⟩ := hm (i+1) (by omega) hi
      cases k with
      | zero => simp [bin]
      | succ k =>
        rw [Nat.add_zero, hu, Nat.mul_right_comm, weight, Nat.mul_assoc]
        exact Nat.dvd_mul_right _ _
  | succ r ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [show k+(r+1) = (k+r)+1 by omega, bin, Nat.mul_add]
      exact Nat.dvd_add (ih i (by omega) (by omega)) (ih (i+1) (by omega) hi)

private theorem small_multiple (n : Nat) (hn : 2 ≤ n) :
    ∃ M : Nat, 0 < M ∧ Common n M ∧ M ≤ 2^(2*n-2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : n = 2
    · subst n
      refine ⟨2, by decide, ?_, by decide⟩
      intro k hk hl
      have hd : k = 1 ∨ k = 2 := by omega
      rcases hd with rfl | rfl <;> decide
    let j := (n+1)/2
    obtain ⟨M, hp, hm, hb⟩ := ih j (by omega) (by omega)
    have ht : j ≤ n := by omega
    refine ⟨M * bin n j, Nat.mul_pos hp (positive ht), ?_, ?_⟩
    · intro k hk hl
      by_cases ha : k ≤ j
      · exact Nat.dvd_trans (hm k hk ha) (Nat.dvd_mul_right _ _)
      have hw := propagate hm k (n-k) j (by omega) (Nat.le_refl _)
      rw [show k + (n-k) = n by omega] at hw
      exact hw
    · have hu := upper (n-1) j
      rw [show n-1+1=n by omega] at hu
      have hc := Nat.mul_le_mul hb hu
      rw [←Nat.pow_add] at hc
      exact Nat.le_trans hc (Nat.pow_le_pow_right (by decide) (by omega))

/-- (x+y+1) choose(x+y,y), the denominator of the beta integral.
    We use only its integer recurrences. -/
private def D (x y : Nat) := (x+y+1)*bin (x+y) y

private theorem upY (x y : Nat) :
    (y+1)*D x (y+1) = (x+y+2)*D x y := by
  unfold D
  rw [show x+(y+1)=(x+y)+1 by omega, Nat.mul_left_comm, weight]

private theorem upX (x y : Nat) :
    (x+1)*D (x+1) y = (x+y+2)*D x y := by
  have hx : (x+1)*bin (x+y+1) y = (x+y+1)*bin (x+y) y := by
    cases y with
    | zero => simp [bin]
    | succ y =>
      have hw := weight (x+(y+1)) y
      rw [bin] at hw ⊢
      grind
  unfold D
  rw [show x+1+y=(x+y)+1 by omega, Nat.mul_left_comm, hx]

/-- A common multiple through x+y+1 is divisible by D x y.
    In the induction the two old quotients are subtracted, because
    1/D(x,y+1) = 1/D(x,y) - 1/D(x+1,y). -/
private theorem denom_dvd {M n : Nat} (hm : Common n M) (x y : Nat)
    (h : x+y+1 ≤ n) : D x y ∣ M := by
  induction y generalizing x with
  | zero =>
    simp only [D, bin, Nat.add_zero, Nat.mul_one]
    exact hm _ (by omega) h
  | succ y ih =>
    obtain ⟨a, ha⟩ := ih x (by omega)
    obtain ⟨b, hb⟩ := ih (x+1) (by omega)
    refine ⟨a-b, Nat.mul_left_cancel (Nat.zero_lt_succ y) ?_⟩
    rw [←Nat.mul_assoc (y+1), upY, Nat.mul_sub, Nat.mul_assoc, ←ha]
    rw [←upX, Nat.mul_assoc (x+1), ←hb]
    rw [show x+y+2 = (y+1)+(x+1) by omega, Nat.add_mul, Nat.add_sub_cancel]

private theorem diagonal (x : Nat) : 2^(2*x) ≤ D x x := by
  induction x with
  | zero => decide
  | succ x ih =>
    have hx : D (x+1) x = 2*D x x := by
      apply Nat.mul_left_cancel (Nat.zero_lt_succ x)
      rw [upX, ←Nat.mul_assoc, show x+x+2 = (x+1)*2 by omega]
    have hy : 2*D (x+1) x ≤ D (x+1) (x+1) := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_succ x)
      rw [upY, ←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [hx] at hy
    rw [show 2*(x+1)=2*x+1+1 by omega, Nat.pow_succ, Nat.pow_succ]
    omega

/-- A composite m can be split into two proper factors in order. -/
private theorem split_factor {m : Nat} (hm : 1 < m) (h : ¬Prime m) :
    ∃ a b, m = a*b ∧ 1 < a ∧ a ≤ b := by
  have he : ∃ a, a ∣ m ∧ a ≠ 1 ∧ a ≠ m := by
    apply Classical.byContradiction
    intro hh
    apply h
    refine ⟨hm, ?_⟩
    intro d hd
    by_cases e : d = 1
    · exact Or.inl e
    · exact Or.inr (Decidable.byContradiction fun hn => hh ⟨d, hd, e, hn⟩)
  obtain ⟨a, ⟨b, he⟩, ha, hf⟩ := he
  have hp : 0 < a := Nat.pos_of_dvd_of_pos (show a ∣ m from ⟨b,he⟩) (by omega)
  have hb : 1 < b := by
    cases b with
    | zero => simp at he; omega
    | succ b => cases b with
      | zero => simp at he; omega
      | succ b => omega
  rcases Nat.le_total a b with hl | hl
  · exact ⟨a,b,he,by omega,hl⟩
  · exact ⟨b,a,he.trans (Nat.mul_comm _ _),hb,hl⟩

private theorem pair_factors {n : Nat} (hn : 16 ≤ n)
    (h : ∀ p, n < p → p ≤ 4*n → ¬Prime p)
    (m : Nat) (hm : 0 < m) (hu : m ≤ 4*n) :
    ∃ c d, m = c*d ∧ c ≤ n ∧ d ≤ n := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases he : m ≤ n
    · exact ⟨m,1,(Nat.mul_one _).symm,he,by omega⟩
    obtain ⟨a,b,hab,ha,hb⟩ := split_factor (m := m) (by omega) (h m (by omega) hu)
    by_cases hf : b ≤ n
    · exact ⟨a,b,hab,by omega,hf⟩
    have hs : a ≤ 4 := by
      by_cases hh : a ≤ 4
      · exact hh
      have hm' := Nat.mul_lt_mul_of_lt_of_lt (show 4 < a by omega) (show n < b by omega)
      omega
    have hbm : b < m := by
      rw [hab]
      have ht := Nat.mul_lt_mul_of_pos_right ha (show 0 < b by omega)
      rw [Nat.one_mul] at ht
      exact ht
    obtain ⟨c,d,hcd,hc,hd⟩ := ih b hbm (by omega) (by omega)
    by_cases hg : a*c ≤ n
    · exact ⟨a*c,d,by rw [hab,hcd,Nat.mul_assoc],hg,hd⟩
    have had : a*d ≤ n := by
      by_cases hl : a*d ≤ n
      · exact hl
      have hj := Nat.mul_lt_mul_of_lt_of_lt (show n < a*c by omega) (show n < a*d by omega)
      have heq : a*c*(a*d) = a*m := by rw [hab,hcd]; ac_rfl
      rw [heq] at hj
      have hk := Nat.mul_le_mul hs hu
      have hm' := Nat.mul_le_mul_right n hn
      omega
    exact ⟨c,a*d,by rw [hab,hcd,Nat.mul_left_comm],hc,had⟩

/-- A deliberately non-sharp interval. -/
theorem prime_between (n : Nat) (hn : 16 ≤ n) :
    ∃ p, Prime p ∧ n < p ∧ p ≤ 4*n := by
  obtain ⟨M, hpos, hm, hu⟩ := small_multiple n (by omega)
  apply Classical.byContradiction
  intro hh
  have h : ∀ p, n < p → p ≤ 4*n → ¬Prime p :=
    fun p h₁ h₂ hp => hh ⟨p, hp, h₁, h₂⟩
  have he : Common (4*n) (M*M) := by
    intro k hk hl
    obtain ⟨a,b,ha,hb,hc⟩ := pair_factors hn h k hk hl
    have ha' : 0 < a := Nat.pos_of_dvd_of_pos (show a ∣ k from ⟨b,ha⟩) hk
    have hb' : 0 < b :=
      Nat.pos_of_dvd_of_pos (show b ∣ k from ⟨a,ha.trans (Nat.mul_comm _ _)⟩) hk
    rw [ha]
    exact Nat.mul_dvd_mul (hm _ ha' hb) (hm _ hb' hc)
  have hd := denom_dvd he (2*n-1) (2*n-1) (by omega)
  have hw := Nat.le_trans (diagonal _) (Nat.le_of_dvd (Nat.mul_pos hpos hpos) hd)
  have hl := Nat.mul_le_mul hu hu
  rw [←Nat.pow_add] at hl
  have hlt := Nat.pow_lt_pow_right (show 1 < 2 by decide)
    (show 2*n-2+(2*n-2) < 2*(2*n-1) by omega)
  exact Nat.not_le_of_gt hlt (Nat.le_trans hw hl)

#print axioms prime_between

end P1.Interval
