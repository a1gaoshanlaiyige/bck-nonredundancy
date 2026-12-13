import OrderedCore

/-!
# Ordered witnesses for the punctured identity

A witness must pass all earlier tests, and its own value is prescribed.
There is no constraint on its later tests. All variables come from
one pool and may repeat. We obtain the same explicit finite estimates
as for unordered relative lists. We do not formalize a better exponent
than 4/3 or a weighted sparsification theorem.
-/

namespace P1

def Ordered (n t : Nat) : Prop :=
  ∃ f : Fin t → Eight (Fin n), ∀ i, ∃ σ : Fin n → Bool,
    evaluate σ (f i) = target ∧ ∀ j, j < i → P (evaluate σ (f j))

theorem Relative.ordered {n t : Nat} (h : Relative n t) : Ordered n t := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,fun i => ?_⟩
  obtain ⟨σ,hσ⟩ := hf i
  exact ⟨σ,(hσ i).1 rfl,fun j hj => (hσ j).2 (by omega)⟩

namespace Ordered
open P1.Trace P1.Spread P1.Dynamic P1.Chronology
variable {n t : Nat}

theorem indices (n : Nat) : (List.finRange n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hlt he
  rw [List.getElem_finRange, List.getElem_finRange] at he
  have e : i = j := congrArg Fin.val he
  omega

private theorem rows_of (h : Ordered n t) :
    ∃ c : Fin t → Eight (Fin n), ∃ V : Fin t → Fin n × Fin n → Rat,
      Tri (fun i => Earlier (c i)) (fun i => Current (c i)) (List.finRange t) V := by
  obtain ⟨c,hc⟩ := h
  let σ := fun i => Classical.choose (hc i)
  refine ⟨c,fun i => raw (σ i),?_⟩
  intro i _
  have hw : evaluate (σ i) (c i) = target ∧ ∀ j, j < i → P (evaluate (σ i) (c j)) :=
    Classical.choose_spec (hc i)
  have hx := raw_valid (show Q (evaluate (σ i) (c i)) from Or.inl hw.1)
  refine ⟨⟨hx.1,hx.2.1,hx.2.2.1 hw.1⟩,?_⟩
  intro j _ he
  have hy := raw_valid (show Q (evaluate (σ i) (c j)) from Or.inr (hw.2 j he))
  exact ⟨hy.1,hy.2.1,hy.2.2.2 (hw.2 j he)⟩

theorem quadratic (h : Ordered n t) : t ≤ n^2 := by
  obtain ⟨c,V,hp⟩ := rows_of h
  have ne : ∀ i j, i < j → key (c i) ≠ key (c j) := by
    intro i j he hz
    have hi := hp j (List.mem_finRange j)
    have hx := (hi.2 i (List.mem_finRange _) he).2.2
    rw [hz,hi.1.2.2] at hx
    contradiction
  have he : (List.finRange t).length ≤
      (cart (List.finRange n) (List.finRange n)).length := by
    apply disjoint_charge _ _ (fun i z => key (c i) = z) (indices t)
    · intro i _
      exact ⟨key (c i), (cart_mem _ _ _ _).mpr
        ⟨List.mem_finRange _,List.mem_finRange _⟩,rfl⟩
    · rintro i _ j _ _ rfl he
      have : ¬ j < i := fun h => ne _ _ h he
      have : ¬ i < j := fun h => ne _ _ h he.symm
      omega
  simpa only [cart_length,List.length_finRange,Nat.pow_two] using he

/-- The same two-parameter expansion bound holds under the
    strictly weaker, upper triangular testing hypothesis. -/
theorem finite (h : Ordered n t) (d k : Nat) (base : 2*d ≤ 2^(2^k)) :
    d^2 * (t - n - 16*d*n) ≤ n^2 * 81^k := by
  obtain ⟨c,V,hv⟩ := rows_of h
  let L := List.finRange n
  obtain ⟨r,U,hn,_,hl,ht,hz⟩ := clear_tri
    (fun i => Earlier (c i)) (fun i => Current (c i))
    (fun i => closed_earlier (c i)) (fun i => stable_current (c i))
    (List.finRange t) (indices t) V hv (L.map fun a => (a,a))
  have hu := unique_pairs ht
    (fun i hi a => hz i hi _ (List.mem_map.mpr ⟨a,List.mem_finRange _,rfl⟩))
  have hc := packed base c U L r (indices n) hn (fun _ _ _ _ => List.mem_finRange _) hu ht
  simp only [L,List.length_map,List.length_finRange] at hl hc
  rw [show n*(8*(2*d))=16*d*n by grind] at hc
  rw [Nat.pow_two,Nat.pow_two]
  apply Nat.le_of_add_le_add_left (a:=(d*d)*(16*d*n))
  by_cases he : 16*d*n ≤ t-n
  · rw [←Nat.mul_add, Nat.add_sub_of_le he]
    exact Nat.le_trans (Nat.mul_le_mul_left (d*d) (by omega : t-n ≤ r.length)) hc
  · rw [Nat.sub_eq_zero_of_le (by omega : t-n ≤ 16*d*n), Nat.mul_zero,Nat.add_zero]
    exact Nat.le_add_right _ _

private theorem large_case (h : Ordered n t) (k : Nat) (base : n ≤ 2^(2^k))
    (ht : 384*n < t) : t^3 ≤ 2048 * 81^k * n^4 := by
  have hq := quadratic h
  rw [Nat.pow_two] at hq
  have hn : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e,Nat.zero_mul] at hq
    omega
  let d := t/(24*n)
  have h₁ : 24*(d*n) ≤ t := by
    rw [show 24*(d*n) = 24*n*d by grind]
    exact Nat.mul_div_le _ _
  have h₂ : t < 24*(d*n) + 24*n := by
    rw [show 24*(d*n) = 24*n*d by grind,←Nat.mul_succ]
    exact Nat.lt_mul_div_succ _ (by omega)
  have hd : 2*d ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [Nat.mul_assoc]
    omega
  have hcut : 8*t ≤ 25*(t-n-16*d*n) := by rw [Nat.mul_assoc 16]; omega
  have hc : 5*t ≤ 128*(d*n) := by omega
  have hf := finite h d k (Nat.le_trans hd base)
  apply Nat.le_of_mul_le_mul_left (c:=200) _ (by decide)
  calc
    200*t^3 = 8*t*(5*t)^2 := by grind
    _ ≤ 25*(t-n-16*d*n)*(128*(d*n))^2 :=
      Nat.mul_le_mul hcut (Nat.pow_le_pow_left hc 2)
    _ = 409600*n^2*(d^2*(t-n-16*d*n)) := by grind
    _ ≤ 409600*n^2*(n^2*81^k) := Nat.mul_le_mul_left _ hf
    _ = 200*(2048 * 81^k * n^4) := by grind

/-- Unconditional finite estimate. All variables use the same budget n.
    The argument applies to relative non-redundancy, not to ordinary
    non-redundancy of P without the promise Q. -/
theorem upper (h : Ordered n t) :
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
theorem upper_log (h : Ordered n t) :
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

end Ordered
end P1

#print axioms P1.Relative.ordered
#print axioms P1.Dynamic.clear_tri
#print axioms P1.Dynamic.split
#print axioms P1.Dynamic.Frame.restrict
#print axioms P1.Chronology.chain
#print axioms P1.Ordered.quadratic
#print axioms P1.Ordered.finite
#print axioms P1.Ordered.upper
#print axioms P1.Ordered.upper_log
