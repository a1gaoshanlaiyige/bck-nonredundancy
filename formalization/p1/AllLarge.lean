import Interval

/-!
# All sufficiently large budgets, with explicit (nonoptimal) constants

Only the prime interval (m,4m] is used, not the prime number theorem.
Integer powers express the estimates without real exponentiation.
-/

namespace P1

theorem pad {n n' t : Nat} (h : Relative n t) (hn : n ≤ n') : Relative n' t := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun i => mapEight (Fin.castLE hn) (f i), ?_⟩
  intro i
  obtain ⟨σ, hw⟩ := hf i
  let τ : Fin n' → Bool := fun j => if e : j.val < n then σ ⟨j.val,e⟩ else false
  refine ⟨τ, ?_⟩
  intro c
  have hτ : (fun j => τ (Fin.castLE hn j)) = σ := by
    funext j
    simp [τ, j.isLt]
  rw [evaluate_map, hτ]
  exact hw c

/-- A common satisfying assignment for each inactive copy. -/
private def idle {K : Type} : Variable K → Bool
  | .inl (i,_) => decide (i = 0)
  | .inr (i,_) => decide (i = 1 ∨ i = 3)

private theorem idle_ok {K : Type} [Lean.Grind.CommRing K] (c : Cell K) :
    P (evaluate idle (tuple c)) := by
  exact Or.inl rfl

private theorem copies {K : Type} [Lean.Grind.CommRing K] [DecidableEq K] (hs : Sidon K)
    {n t : Nat} (v : Code (Variable K) n) (u : Code (Cell K) t)
    {r : Nat} (hr : 0 < r) : Relative (r*n) (r*t) := by
  let V' := (Code.fin r).prod v hr
  let T' := (Code.fin r).prod u hr
  refine ⟨fun i => mapEight (fun x => V'.enc ((T'.dec i).1,x)) (tuple (T'.dec i).2), ?_⟩
  intro i
  let paint : Fin r × Variable K → Bool := fun p =>
    if p.1 = (T'.dec i).1 then assignment (T'.dec i).2 p.2 else idle p.2
  refine ⟨fun x => paint (V'.dec x), ?_⟩
  intro c
  have he : (T'.dec c).1 = (T'.dec i).1 ∧ (T'.dec c).2 = (T'.dec i).2 ↔ c = i := by
    rw [←Prod.ext_iff]
    constructor
    · intro eq
      simpa only [T'.enc_dec] using congrArg T'.enc eq
    · exact congrArg T'.dec
  simp only [evaluate_map, V'.dec_enc, paint, Ne, ←he]
  by_cases hx : (T'.dec c).1 = (T'.dec i).1
  · simp only [hx, true_and]
    exact private_square hs _ _
  · simp only [hx, false_and, not_false_eq_true]
    exact ⟨fun z => z.elim, fun _ => idle_ok _⟩

theorem prime_copies {p : Nat} (hp : Prime p) (h : 2 < p)
    {r : Nat} (hr : 0 < r) : Relative (r*(4*p^4+4*p^3)) (r*p^5) := by
  letI : NeZero p := ⟨by omega⟩
  have h₀ : 0 < p := by omega
  let c := Code.fin p
  let pair := c.prod c h₀
  let vert := c.prod pair h₀
  have hv : 0 < p*(p*p) := Nat.mul_pos h₀ (Nat.mul_pos h₀ h₀)
  let side := vert.prod c hv
  let four := Code.fin 4
  let vars := (four.prod vert (by decide)).sum (four.prod side (by decide))
  let cells := vert.prod pair hv
  apply copies (prime_sidon hp h) (vars.resize ?_) (cells.resize ?_) hr
  · simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [Nat.add_comm]
    ac_rfl
  · simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    ac_rfl

private theorem scale {n : Nat} (hn : 2560*16^4 ≤ n) :
    ∃ d, 16 ≤ d ∧ 2560*d^4 ≤ n ∧ n < 2560*(d+1)^4 := by
  have scan (k : Nat) : ∃ d, 16 ≤ d ∧ 2560*d^4 ≤ n ∧ (n < 2560*(d+1)^4 ∨ k ≤ d) := by
    induction k with
    | zero => exact ⟨16, by decide, hn, Or.inr (by decide)⟩
    | succ k ih =>
      obtain ⟨d,hd,hl,hr⟩ := ih
      rcases Nat.lt_or_ge n (2560*(d+1)^4) with h | h
      · exact ⟨d,hd,hl,Or.inl h⟩
      · exact ⟨d+1,by omega,h,Or.inr (by omega)⟩
  obtain ⟨d,hd,hl,hr⟩ := scan (n+1)
  have : d ≤ d^4 := Nat.le_pow (by decide)
  exact ⟨d,hd,hl,by omega⟩

private theorem size_choice {n : Nat} (hn : 2560*16^4 ≤ n) :
    ∃ p r, Prime p ∧ 2 < p ∧ 0 < r ∧
      2*(r*(4*p^4+4*p^3)) ≤ n ∧ n < 2560*p^4 ∧ n*p ≤ 20*(r*p^5) := by
  obtain ⟨d,hd,hl,hr⟩ := scale hn
  obtain ⟨p,hp,hlo,hhi⟩ := Interval.prime_between d hd
  have h₀ : 0 < p := by omega
  have he : 0 < p^4 := Nat.pow_pos h₀
  have hx : p^3*4 ≤ p^4 := by
    rw [Nat.pow_succ p 3]
    exact Nat.mul_le_mul_left _ (by omega)
  have hu : p^4 ≤ (4*d)^4 := Nat.pow_le_pow_left hhi 4
  rw [Nat.mul_pow] at hu
  have hu' : (d+1)^4 ≤ p^4 := Nat.pow_le_pow_left hlo 4
  let m := 4*p^4+4*p^3
  have hm : 0 < m := by omega
  have hm' : m ≤ 5*p^4 := by omega
  have hN : 2*m ≤ n := by omega
  let r := n/(2*m)
  have hpos : 0 < r := Nat.div_pos hN (by omega)
  have fit : 2*(r*m) ≤ n := by
    rw [Nat.mul_left_comm]
    exact Nat.div_mul_le_self _ _
  have hfill : n < 4*(r*m) := by
    have rem := Nat.mod_lt n (show 0 < 2*m by omega)
    have div : 2*m*r + n%(2*m) = n := Nat.div_add_mod n (2*m)
    rw [Nat.mul_comm (2*m), Nat.mul_left_comm r 2] at div
    have hlow := Nat.le_mul_of_pos_left m hpos
    omega
  have hbound : n ≤ 20*(r*p^4) := by
    have h' := Nat.mul_le_mul_left r hm'
    rw [Nat.mul_left_comm r 5] at h'
    omega
  refine ⟨p,r,hp,by omega,hpos,fit,by omega,?_⟩
  have hu'' := Nat.mul_le_mul_right p hbound
  rw [Nat.mul_assoc 20, Nat.mul_assoc r, ←Nat.pow_succ] at hu''
  exact hu''

/-- Each sufficiently large n separately supports the two lower bounds.
    Here t is a number of relative clauses, u a number of switched clauses.
    The integer inequalities mean t > c n^(5/4) and u > c' n^(9/4). -/
theorem all_large (n : Nat) (hn : 2560*16^4 ≤ n) :
    ∃ t u : Nat, Relative n t ∧ Ordinary n t ∧ Switched n u ∧
      n^5 < 2560*20^4*t^4 ∧ n^9 < 2560*40^4*u^4 := by
  obtain ⟨p,r,hp,hlo,hpos,fit,hu,hbound⟩ := size_choice hn
  let m := r*(4*p^4+4*p^3)
  let t := r*p^5
  let s := n-m
  have h₀ : 0 < n := by omega
  have hf : m ≤ n := by omega
  have hleft : n ≤ 2*s := by omega
  have hb : 0 < t := Nat.mul_pos hpos (Nat.pow_pos (by omega))
  have base : Relative m t := prime_copies hp hlo hpos
  have hrel := pad base hf
  have hsw := switches base s hb
  rw [show m+s=n by omega] at hsw
  refine ⟨t,t*s,hrel,ordinary hrel,hsw,?_,?_⟩
  · calc
      n^5 = n*n^4 := by rw [Nat.mul_comm, ←Nat.pow_succ]
      _ < (2560*p^4)*n^4 := Nat.mul_lt_mul_of_pos_right hu (Nat.pow_pos h₀)
      _ = 2560*(n*p)^4 := by rw [Nat.mul_pow n p]; ac_rfl
      _ ≤ 2560*(20*t)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbound 4)
      _ = 2560*20^4*t^4 := by rw [Nat.mul_pow, Nat.mul_assoc]
  · have hcross : n*(n*p) ≤ 40*(t*s) := by
      have ht : n*(n*p) ≤ (2*s)*(20*t) := Nat.mul_le_mul hleft hbound
      rw [show (2*s)*(20*t) = 40*(t*s) by
        change (2*s)*(20*t) = (2*20)*(t*s)
        ac_rfl] at ht
      exact ht
    calc
      n^9 = n*(n^4*n^4) := by rw [←Nat.pow_add, Nat.mul_comm, ←Nat.pow_succ]
      _ < (2560*p^4)*(n^4*n^4) :=
        Nat.mul_lt_mul_of_pos_right hu (Nat.mul_pos (Nat.pow_pos h₀) (Nat.pow_pos h₀))
      _ = 2560*(n*(n*p))^4 := by rw [Nat.mul_pow, Nat.mul_pow]; ac_rfl
      _ ≤ 2560*(40*(t*s))^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcross 4)
      _ = 2560*40^4*(t*s)^4 := by rw [Nat.mul_pow 40, Nat.mul_assoc 2560]

#print axioms pad
#print axioms prime_copies
#print axioms all_large

end P1
