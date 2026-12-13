import Unbounded
import Interval

/-!
# The BCK lower bounds at every sufficiently large budget

This file uses the elementary prime interval in the P₁ development and the
BCK table and slice proofs. It uses prime residue rings instead of fields
of order a power of two. The theorem at the end is expressed with integer
base-two logarithms. Both predicates have the same variable budget n.
-/

namespace BCK.Budget
open BCK.Cycles BCK.Slices BCK.Finite

/-- Disjoint copies. Every copy other than the active copy receives
    the common satisfying assignment, not a private witness. -/
theorem copies {n t r : Nat} (h : HasBCK n t) (hr : 0 < r) :
    HasBCK (r*n) (r*t) := by
  obtain ⟨f, ⟨τ,ht⟩, hw⟩ := h
  let V := (Code.fin r).prod (Code.fin n) hr
  let T := (Code.fin r).prod (Code.fin t) hr
  refine ⟨fun c j => V.enc ((T.dec c).1, f (T.dec c).2 j), ?_, ?_⟩
  · refine ⟨fun x => τ (V.dec x).2, ?_⟩
    intro c
    simp only [V.dec_enc]
    exact ht _
  · intro i
    obtain ⟨σ,hσ⟩ := hw (T.dec i).2
    let paint : Fin r × Fin n → Colour := fun z =>
      if z.1 = (T.dec i).1 then σ z.2 else τ z.2
    refine ⟨fun x => paint (V.dec x), ?_⟩
    intro c
    have he : (T.dec c).1 = (T.dec i).1 ∧ (T.dec c).2 = (T.dec i).2 ↔ c = i := by
      rw [←Prod.ext_iff]
      constructor
      · intro eq
        simpa only [T.enc_dec] using congrArg T.enc eq
      · exact congrArg T.dec
    simp only [V.dec_enc, paint, ←he]
    by_cases hx : (T.dec c).1 = (T.dec i).1
    · simp only [hx, true_and]
      exact hσ _
    · simp only [hx, false_and]
      exact ⟨fun z => z.elim, fun _ => ht _⟩

theorem pad {n n' t : Nat} (h : HasBCK n t) (hn : n ≤ n') : HasBCK n' t := by
  obtain ⟨f, ⟨τ,ht⟩, hw⟩ := h
  let extend := fun (σ : Fin n → Colour) (j : Fin n') =>
    if e : j.val < n then σ ⟨j.val,e⟩ else 0
  have he (σ : Fin n → Colour) (j : Fin n) : extend σ (Fin.castLE hn j) = σ j := by
    simp [extend]
  refine ⟨fun c r => Fin.castLE hn (f c r), ⟨extend τ, ?_⟩, ?_⟩
  · intro c
    simp only [he]
    exact ht c
  · intro i
    obtain ⟨σ,hσ⟩ := hw i
    refine ⟨extend σ, ?_⟩
    intro c
    simp only [he]
    exact hσ c

theorem pad_bits {n n' t : Nat} (h : HasBoolBCK n t) (hn : n ≤ n') : HasBoolBCK n' t := by
  obtain ⟨f, ⟨τ,ht⟩, hw⟩ := h
  let extend := fun (σ : Fin n → Bool) (j : Fin n') =>
    if e : j.val < n then σ ⟨j.val,e⟩ else false
  have he (σ : Fin n → Bool) (j : Fin n) : extend σ (Fin.castLE hn j) = σ j := by
    simp [extend]
  refine ⟨fun c a b => Fin.castLE hn (f c a b), ⟨extend τ, ?_⟩, ?_⟩
  · intro c
    simp only [he]
    exact ht c
  · intro i
    obtain ⟨σ,hσ⟩ := hw i
    refine ⟨extend σ, ?_⟩
    intro c
    simp only [he]
    exact hσ c

section Lines

variable {K : Type} [Lean.Grind.CommRing K] [DecidableEq K]

def incident (p l : K × K) : Bool := decide (p.2 = l.1 * p.1 + l.2)

theorem lines (hz : ∀ x y : K, x*y = 0 → x = 0 ∨ y = 0) :
    NoRectangle (@incident K _ _) := by
  rintro ⟨x, y⟩ ⟨z, w⟩ ⟨u, a⟩ ⟨v, b⟩
  simp only [incident, decide_eq_true_eq, Prod.mk.injEq]
  intro h₁ h₂ h₃ h₄
  have h : (u-v)*(x-z) = 0 := by grind
  rcases hz _ _ h with hu | hx
  · right; grind
  · left; grind

private def chart (t : K × K × K) : Edge (@incident K _ _) :=
  ⟨((t.1, t.2.1 * t.1 + t.2.2), t.2), by simp [incident]⟩

private def coords (e : Edge (@incident K _ _)) : K × K × K :=
  (e.val.1.1, e.val.2)

private theorem chart_coords (e : Edge (@incident K _ _)) : chart (coords e) = e := by
  rcases e with ⟨⟨⟨x,y⟩, ⟨m,b⟩⟩, h⟩
  simp only [incident, decide_eq_true_eq] at h
  subst y
  rfl

end Lines

/-- d-dimensional slice construction. The endpoint cost is exactly
    2d times the number p^(3d-1) of choices of the other data. -/
theorem prime_block {p d : Nat} (hp : P1.Prime p) (hd : 0 < d) :
    HasBCK (p^(3*d) + d*p^(3*d-1)*2) (d*p^(3*d)) := by
  have h₀ : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
  letI : NeZero p := ⟨by omega⟩
  let c := Code.fin p
  let z := c.prod c h₀
  let r := ((c.prod z h₀).byIso coords chart chart_coords (by intro t; rfl)).resize
    (show p*(p*p) = p^3 by simp [Nat.pow_succ, Nat.mul_assoc])
  have hg := lines (fun x y : Fin p => P1.fin_product_zero hp)
  cases d with
  | zero => omega
  | succ k =>
    have hh := with_counts hg z z r (Nat.pow_pos h₀) k
    have he : p^(3*(k+1)-1) = (p^3)^k * (p*p) := by
      rw [show 3*(k+1)-1=3*k+2 by omega, Nat.pow_add, Nat.pow_mul, Nat.pow_two]
    rw [he, Nat.pow_mul]
    rw [←Nat.two_mul] at hh
    have ha : (k+1)*((p^3)^k*(p*p))*2 = ((k+1)*(p^3)^k) * (2*(p*p)) := by ac_rfl
    rw [ha]
    exact hh

/-- The slack pays for rounding the dimension down and leaving one
    full prime cube for packing many disjoint copies. -/
private theorem slack (u : Nat) (hu : 12 ≤ u) :
    (2*(3*(u+3))+1)*(3*(u+3)) ≤ 2^u := by
  induction hu with
  | refl => decide
  | @step u hu ih =>
    rw [Nat.pow_succ]
    have h : (2*(3*(u+1+3))+1)*(3*(u+1+3)) ≤ (2*(3*(u+3))+1)*(3*(u+3))*2 := by
      simp only [Nat.mul_add, Nat.add_mul]
      omega
    exact Nat.le_trans h (Nat.mul_le_mul_right _ ih)

private theorem dimension {L : Nat} (hl : 2^12 ≤ L) :
    ∃ d : Nat, 2 ≤ d ∧ (d+1)*(3*(L.log2+3)) ≤ L ∧
      L ≤ (3*(L.log2+3)+1)*d := by
  have hn : L ≠ 0 := by omega
  let b := 3*(L.log2+3)
  have hb : 0 < b := by omega
  have hf : (2*b+1)*b ≤ L :=
    Nat.le_trans (slack L.log2 ((Nat.le_log2 hn).mpr hl)) (Nat.log2_self_le hn)
  let d := L/b-1
  have hf' := (Nat.le_div_iff_mul_le hb).mpr hf
  have hd : 2*b ≤ d := by omega
  have hx : d+1 = L/b := by omega
  have he : L < (d+2)*b := (Nat.div_lt_iff_lt_mul hb).mp (by omega)
  refine ⟨d, by omega, ?_, ?_⟩
  · change (d+1)*b ≤ L
    rw [hx]
    exact Nat.div_mul_le_self _ _
  · change L ≤ (b+1)*d
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm b d]
    rw [Nat.add_mul] at he
    omega

private theorem room {n p L d : Nat} (hn : 2^L ≤ n) (hp : p ≤ 4*L)
    (hd : (d+1)*(3*(L.log2+3)) ≤ L) : 6*L*p^(3*d) ≤ n := by
  have hx : 4*L ≤ 2^(L.log2+3) := by
    have ht : L < 2^(L.log2+1) := Nat.lt_log2_self
    rw [show L.log2+3=L.log2+1+2 by omega,Nat.pow_add]
    omega
  have hy : 6*L ≤ 2^(3*(L.log2+3)) := by
    have he : 6*L ≤ 2^(L.log2+3+1) := by rw [Nat.pow_succ]; omega
    exact Nat.le_trans he (Nat.pow_le_pow_right (by decide) (by omega))
  have hh := Nat.mul_le_mul hy (Nat.pow_le_pow_left (Nat.le_trans hp hx) (3*d))
  rw [←Nat.pow_mul, ←Nat.pow_add] at hh
  have he : 3*(L.log2+3)+(L.log2+3)*(3*d) = (d+1)*(3*(L.log2+3)) := by
    rw [Nat.add_mul d 1, Nat.one_mul, Nat.add_comm]
    ac_rfl
  rw [he] at hh
  exact Nat.le_trans hh (Nat.le_trans (Nat.pow_le_pow_right (by decide) hd) hn)

private theorem efficient {n L : Nat} (hn : 2^L ≤ n) (hl : 2^12 ≤ L) :
    ∃ N T : Nat, HasBCK N T ∧ 0 < N ∧ N ≤ T ∧ 3*L*N ≤ n ∧
      L*N ≤ (3*(L.log2+4))*T := by
  obtain ⟨d, hd, hu, hv⟩ := dimension hl
  obtain ⟨p, hp, hlo, hhi⟩ := P1.Interval.prime_between L (by omega)
  let z := p^(3*d-1)
  let M := p^(3*d)
  let N := M+d*z*2
  let T := d*M
  have hm : 0 < M := Nat.pow_pos (by omega)
  have hz : p*z=M := by
    unfold z M
    rw [←Nat.pow_succ', show (3*d-1).succ=3*d by omega]
  have hsmall : 2*d ≤ p := by
    have hh := Nat.mul_le_mul_left (d+1) (show 2 ≤ 3*(L.log2+3) by omega)
    omega
  have hdoub : N ≤ 2*M := by
    have hh := Nat.mul_le_mul_right z hsmall
    rw [hz, show 2*d*z=d*z*2 by ac_rfl] at hh
    omega
  have ht : 2*M ≤ T := Nat.mul_le_mul_right M hd
  refine ⟨N,T,prime_block hp (by omega),by omega,Nat.le_trans hdoub ht,?_,?_⟩
  · have hh := Nat.mul_le_mul_left (3*L) hdoub
    rw [show 3*L*(2*M)=6*L*M by
      change 3*L*(2*M)=(3*2)*L*M
      ac_rfl] at hh
    exact Nat.le_trans hh (room hn hhi hu)
  · have hshared : L*M ≤ (3*(L.log2+3)+1)*T := by
      rw [show T=d*M from rfl, ←Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hv
    have hprivate : L*(d*z*2) ≤ 2*T := by
      rw [show L*(d*z*2)=2*d*(L*z) by ac_rfl]
      have hh := Nat.mul_le_mul_right z (Nat.le_of_lt hlo)
      rw [hz] at hh
      rw [show T=d*M from rfl, ←Nat.mul_assoc 2 d M]
      exact Nat.mul_le_mul_left _ hh
    unfold N
    rw [Nat.mul_add, show 3*(L.log2+4)=(3*(L.log2+3)+1)+2 by omega, Nat.add_mul]
    exact Nat.add_le_add hshared hprivate

/-- Pack three times as many copies in the ternary instance as in
    the Boolean instance. The latter spends three bits per variable.
    Both are padded to the same n, independently. -/
private theorem pack {n L N T : Nat} (hL : 0 < L)
    (h : HasBCK N T) (hp : 0 < N) (he : N ≤ T)
    (hf : 3*L*N ≤ n) (hg : L*N ≤ (3*(L.log2+4))*T) :
    ∃ t, HasBCK n (3*t) ∧ HasBoolBCK n t ∧ n*L ≤ 9*(L.log2+5)*t := by
  let r := n/(3*N)
  have hk : 0 < 3*N := by omega
  have hr : L ≤ r := (Nat.le_div_iff_mul_le hk).mpr (by
    rw [show L*(3*N)=3*L*N by ac_rfl]
    exact hf)
  have hr' : 0 < r := Nat.lt_of_lt_of_le hL hr
  have hc : (3*r)*N ≤ n := by
    rw [show (3*r)*N=r*(3*N) by ac_rfl]
    exact Nat.div_mul_le_self _ _
  have h₁ := pad (copies h (r := 3*r) (by omega)) hc
  have h₂ := pad_bits (toBool (copies h hr')) (n' := n) (by rw [←Nat.mul_assoc]; exact hc)
  rw [Nat.mul_assoc 3 r T] at h₁
  refine ⟨r*T, h₁, h₂, ?_⟩
  have hupper : n ≤ 3*r*N + 3*N := by
    have hdiv : r*(3*N) + n%(3*N) = n := by
      rw [Nat.mul_comm r]
      exact Nat.div_add_mod _ _
    have hrem := Nat.mod_lt n hk
    rw [show r*(3*N)=3*r*N by ac_rfl] at hdiv
    omega
  have hrem : L*N ≤ r*T := Nat.mul_le_mul hr he
  calc
    n*L ≤ (3*r*N+3*N)*L := Nat.mul_le_mul_right _ hupper
    _ = (3*r)*(L*N)+3*(L*N) := by
      rw [Nat.add_mul]
      congr 1 <;> ac_rfl
    _ ≤ (3*r)*((3*(L.log2+4))*T)+3*(r*T) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hg) (Nat.mul_le_mul_left _ hrem)
    _ = (9*(L.log2+4)+3)*(r*T) := by
      rw [Nat.add_mul]
      change _ = (3*3)*(L.log2+4)*(r*T)+3*(r*T)
      congr 1
      ac_rfl
    _ ≤ 9*(L.log2+5)*(r*T) := Nat.mul_le_mul_right _ (by omega)

/-- Put L = floor(log₂ n) and u = floor(log₂ L). In both instances n
    is the number of available variables. The two numbers of clauses
    are 3t and t, respectively, and 9(u+5)t is at least nL. -/
theorem all_large_strong (n : Nat) (hn : 2^12 ≤ n.log2) :
    ∃ t, HasBCK n (3*t) ∧ HasBoolBCK n t ∧ n*n.log2 ≤ 9*(n.log2.log2+5)*t := by
  have hne : n ≠ 0 := by
    intro he
    rw [he] at hn
    exact (by decide : ¬ (2^12 ≤ (0:Nat).log2)) hn
  obtain ⟨N,T,h,hp,he,hf,hg⟩ := efficient (Nat.log2_self_le hne) hn
  exact pack (by omega) h hp he hf hg

theorem all_large (n : Nat) (hn : 2^12 ≤ n.log2) :
    ∃ t, NR n (3*t) ∧ NRBits n t ∧ n*n.log2 ≤ 9*(n.log2.log2+5)*t := by
  obtain ⟨t,h,hb,ht⟩ := all_large_strong n hn
  exact ⟨t, to_NR h, to_NRBits hb, ht⟩

#print axioms copies
#print axioms lines
#print axioms prime_block
#print axioms all_large_strong
#print axioms all_large

end BCK.Budget
