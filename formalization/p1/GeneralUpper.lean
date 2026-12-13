import LevelGrowth

/-!
# P₁ with no hypotheses on the links

For t relative clauses on n bits, including all repetitions of variables,
the final theorem gives t³ ≤ 2048 · 81^(⌊log₂ ⌊log₂ n⌋⌋ + 1) · n⁴
with Lean's log₂ 0 = 0. We include a bound with an ordinary power of
the logarithm, and a sharper finite two-parameter version.

The argument squares the raw witness rows. Their target pairs give an
identity minor. Elimination on the n diagonal coordinates allows every
retained nonaligned pair to be used for packing, regardless of position.
After peeling low degrees, iterate this packing, then use the rational
projection estimate on the squared rows.

This proves a 4/3 exponent up to logarithms. It does not formalize an
improvement below 4/3 or an ordered-witness variant.
-/

namespace P1.General
open P1.Trace P1.Spread

private theorem fin_nodup (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hlt he
  rw [List.getElem_finRange, List.getElem_finRange] at he
  have e : i = j := congrArg Fin.val he
  omega

variable {n t : Nat}

private theorem rows_of (h : Relative n t) :
    ∃ c : Fin t → Eight (Fin n), ∃ V : Fin t → Fin n × Fin n → Rat,
      Minor (List.finRange t) V (fun i => key (c i)) ∧
      ∀ i j, Tensor (c j) (V i) ∧ Local (c j) (V i) := by
  obtain ⟨c,hc⟩ := h
  let σ := fun i => Classical.choose (hc i)
  have hw : ∀ i j, (j=i → evaluate (σ i) (c j) = target) ∧
      (j≠i → P (evaluate (σ i) (c j))) :=
    fun i => Classical.choose_spec (hc i)
  have hq : ∀ i j, Q (evaluate (σ i) (c j)) := by
    intro i j
    by_cases he : j=i
    · exact Or.inl ((hw i j).1 he)
    · exact Or.inr ((hw i j).2 he)
  refine ⟨c,fun i => raw (σ i),⟨?_,?_⟩,?_⟩
  · exact fun i _ => (raw_valid (hq i i)).2.2.1 ((hw i i).1 rfl)
  · exact fun i _ j _ e => (raw_valid (hq i j)).2.2.2 ((hw i j).2 (Ne.symm e))
  · exact fun i j => ⟨(raw_valid (hq i j)).1,(raw_valid (hq i j)).2.1⟩

theorem quadratic (h : Relative n t) : t ≤ n^2 := by
  obtain ⟨c,V,hp,_⟩ := rows_of h
  have he : (List.finRange t).length ≤
      (cart (List.finRange n) (List.finRange n)).length := by
    apply disjoint_charge _ _ (fun i z => key (c i) = z) (fin_nodup t)
    · intro i _
      exact ⟨key (c i), (cart_mem _ _ _ _).mpr
        ⟨List.mem_finRange _,List.mem_finRange _⟩,rfl⟩
    · rintro i hi j hj _ rfl he
      apply Classical.byContradiction
      intro hn
      have ha : V i (key (c j)) = 0 := hp.2 i hi j hj hn
      have hb : V i (key (c i)) = 1 := hp.1 i hi
      rw [he,hb] at ha
      contradiction
  simpa only [cart_length,List.length_finRange,Nat.pow_two] using he

/-- k is the number of level-set expansions. The payoff d is available
    once 2d is at most 2^(2^k); only double-logarithmically many rounds
    are required. Subtraction on Nat is truncated. -/
theorem finite (h : Relative n t) (d k : Nat) (base : 2*d ≤ 2^(2^k)) :
    d^2 * (t - n - 16*d*n) ≤ n^2 * 81^k := by
  obtain ⟨c,V,hp,hv⟩ := rows_of h
  let L := List.finRange n
  let T := List.finRange t
  obtain ⟨s,U,hs,_,hl,hm,hh,hz⟩ :=
    eliminate (closed_all c T) _ T (fin_nodup t) V
      (fun i _ j _ => hv i j) hp (L.map fun a => (a,a))
  have hu : Unique c s := pair_unique hm
    (fun i hi j _ => (hh i hi j (List.mem_finRange _)).2)
    (fun i hi x => hz i hi _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩))
  obtain ⟨l,r,h₁,h₂,hsr,hle,hls,hc,hd⟩ :=
    peel c (8*(2*d)) L s (fin_nodup n) hs (fun _ _ _ _ => List.mem_finRange _)
  have hr : Unique c r := fun i hi j hj => hu i (hsr i hi) j (hsr j hj)
  have hpm : Minor r U (fun i => key (c i)) :=
    ⟨fun i hi => hm.1 i (hsr i hi), fun i hi j hj => hm.2 i (hsr i hi) j (hsr j hj)⟩
  have hrow := core_bound h₁ h₂ hc hr
    (fun i hi j _ => (hh i (hsr _ hi) j (List.mem_finRange _)).1) hpm hd base
  simp only [T,L,List.length_map,List.length_finRange] at hl hle hls
  have he : t-n-16*d*n ≤ r.length := by
    rw [show n*(8*(2*d))=16*d*n by grind] at hls
    omega
  have hx : (3^k*3^k)*(3^k*3^k) = 81^k := by
    rw [←Nat.mul_pow,←Nat.mul_pow]
  rw [hx] at hrow
  rw [Nat.pow_two,Nat.pow_two]
  exact Nat.le_trans (Nat.le_trans (Nat.mul_le_mul_left _ he) hrow)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul hle hle))

private theorem large_case (h : Relative n t) (k : Nat) (base : n ≤ 2^(2^k))
    (ht : 384*n < t) : t^3 ≤ 2048 * 81^k * n^4 := by
  have hq := quadratic h
  have hn : 0 < n := by
    by_cases hz : n = 0
    · subst n
      simp at hq ht
      omega
    · omega
  let d := t/(24*n)+1
  have hn' : 0 < 24*n := by omega
  have hd : 2*d ≤ n := by
    have hl : d ≤ n / 2 := by
      apply (Nat.div_lt_iff_lt_mul hn').mpr
      have hy : 0 < n*n := Nat.mul_pos hn hn
      rw [Nat.pow_two] at hq
      have hp : 384 < n := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le ht hq)
      have hm : n*n < 24*(n/2)*n := Nat.mul_lt_mul_of_pos_right (by omega) hn
      rw [show n/2*(24*n) = 24*(n/2)*n by grind]
      omega
    omega
  have ht₁ : t ≤ 24*(d*n) := by
    rw [show 24*(d*n) = 24*n*d by grind]
    exact Nat.le_of_lt (Nat.lt_mul_div_succ _ hn')
  have ht₂ : 24*(d*n) ≤ t + 24*n := by
    rw [show 24*(d*n) = 24*n*d by grind]
    unfold d
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have hcut : 9*t ≤ 32*(t-n-16*d*n) := by
    rw [Nat.mul_assoc 16]
    omega
  have hf := finite h d k (Nat.le_trans hd base)
  have h₁ := Nat.mul_le_mul hcut (Nat.pow_le_pow_left ht₁ 2)
  have h₂ := Nat.mul_le_mul_left (18432*n^2) hf
  apply Nat.le_of_mul_le_mul_left (c:=9) _ (by decide)
  calc
    9*t^3 = 9*t*t^2 := by grind
    _ ≤ 32*(t-n-16*d*n)*(24*(d*n))^2 := h₁
    _ = 18432*n^2*(d^2*(t-n-16*d*n)) := by grind
    _ ≤ 18432*n^2*(n^2*81^k) := h₂
    _ = 9*(2048 * 81^k * n^4) := by grind

/-- Unconditional finite estimate. All variables use the same budget n.
    The argument applies to relative non-redundancy, not to ordinary
    non-redundancy of P without the promise Q. -/
theorem upper (h : Relative n t) :
    t^3 ≤ 2048 * 81^(n.log2.log2+1) * n^4 := by
  let k := n.log2.log2+1
  have hb : n ≤ 2^(2^k) := by
    have h₁ := Nat.lt_log2_self (n:=n)
    have h₂ : n.log2 < 2^k := Nat.lt_log2_self
    exact Nat.le_trans (Nat.le_of_lt h₁) (Nat.pow_le_pow_right (by decide) h₂)
  by_cases ht : t ≤ 384*n
  · have hq := Nat.mul_le_mul (Nat.pow_le_pow_left ht 2) (quadratic h)
    have he : 81 ≤ 81^k := by
      have hg : 1 ≤ k := by unfold k; omega
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (n:=81) (by decide) hg
    have hx : 384^2 ≤ 2048 * 81^k := by omega
    calc
      t^3 = t^2 * t := by grind
      _ ≤ (384*n)^2 * n^2 := hq
      _ = 384^2 * n^4 := by grind
      _ ≤ 2048 * 81^k * n^4 := Nat.mul_le_mul_right _ hx
  · exact large_case h k hb (by omega)

/-- A slightly weaker version exposing the 4/3 exponent up to
    logarithms, with no asymptotic notation. -/
theorem upper_log (h : Relative n t) :
    t^3 ≤ 2^18 * (n.log2+1)^7 * n^4 := by
  have hh : 2^n.log2.log2 ≤ n.log2+1 := by
    by_cases he : n.log2 = 0
    · rw [he]; decide
    · exact Nat.le_succ_of_le (Nat.log2_self_le he)
  have hu : 81^(n.log2.log2+1) ≤ (2*(n.log2+1))^7 := by
    have hk : 2^(n.log2.log2+1) ≤ 2*(n.log2+1) := by
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.mul_le_mul_left _ hh
    apply Nat.le_trans (Nat.pow_le_pow_left (show 81≤2^7 by decide) _)
    rw [Nat.pow_right_comm]
    exact Nat.pow_le_pow_left hk _
  apply Nat.le_trans (upper h)
  apply Nat.mul_le_mul_right
  apply Nat.le_trans (Nat.mul_le_mul_left 2048 hu)
  rw [Nat.mul_pow,←Nat.mul_assoc]
  exact Nat.le_refl _

end P1.General

#print axioms P1.Trace.eliminate
#print axioms P1.Trace.leverage
#print axioms P1.Spread.pair_unique
#print axioms P1.Spread.spread
#print axioms P1.Spread.peel
#print axioms P1.Spread.core_bound
#print axioms P1.General.quadratic
#print axioms P1.General.finite
#print axioms P1.General.upper
#print axioms P1.General.upper_log
