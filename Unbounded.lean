import Finite

/-!
# Explicit nonlinearity of BCK and BoolBCK

The statements about all sufficiently large bounds are unconditional.
They use a rectangular grid over the natural numbers, not a finite-field
existence theorem. The separate lemma affine_counts records the exact
alternative count when a finite field and a numbering are supplied.

A private witness for clause i passes exactly the clauses other than i.
This already excludes repetitions, even without any syntactic test for them.
-/

namespace BCK
open BCK.Cycles BCK.Slices BCK.Encoding BCK.Finite

/-- There is a non-redundant BCK instance on n available variables. -/
def NR (n t : Nat) : Prop :=
  ∃ f : Fin t → Colour → Fin n,
    ∀ i, ∃ σ : Fin n → Colour, ∀ c,
      Good (σ (f c 0)) (σ (f c 1)) (σ (f c 2)) ↔ c ≠ i

/-- The nine inputs are indexed by row and column. -/
def NRBits (n t : Nat) : Prop :=
  ∃ f : Fin t → Colour → Colour → Fin n,
    ∀ i, ∃ σ : Fin n → Bool, ∀ c,
      BoolBCK (fun u v => σ (f c u v)) ↔ c ≠ i

theorem to_NR {n t : Nat} (h : HasBCK n t) : NR n t := by
  obtain ⟨f, _, hw⟩ := h
  refine ⟨f, ?_⟩
  intro i
  obtain ⟨σ, hs⟩ := hw i
  refine ⟨σ, fun c => ⟨fun hGood hci => ?_, (hs c).2⟩⟩
  exact forbidden _ _ _ ((hs c).1 hci) hGood

theorem to_NRBits {n t : Nat} (h : HasBoolBCK n t) : NRBits n t := by
  obtain ⟨f, _, hw⟩ := h
  refine ⟨f, ?_⟩
  intro i
  obtain ⟨σ, hs⟩ := hw i
  refine ⟨σ, fun c => ⟨fun hGood hci => ?_, (hs c).2⟩⟩
  exact id_forbidden _ ((hs c).1 hci) hGood

/-- Conditional companion for the field construction. This result is not
    used in the grid argument below. -/
theorem affine_counts {K : Type} [Lean.Grind.Field K] [DecidableEq K]
    {q : Nat} (c : Code K q) (hq : 0 < q) (k : Nat) :
    let m := q*(q*q)
    HasBCK (m^(k+1) + ((k+1) * m^k) * (q*q + q*q)) ((k+1) * m^(k+1)) := by
  let z := c.prod c hq
  exact with_counts Affine.noRectangle z z
    ((c.prod z hq).byIso Affine.readEdge Affine.param Affine.param_read Affine.read_param)
    (Nat.mul_pos hq (Nat.mul_pos hq hq)) k

namespace Grid

/-- We count even grid points not incident with any of the chosen lines. -/
abbrev Point (q : Nat) := Fin q × Fin (2*(q*q))
abbrev Line (q : Nat) := Fin q × Fin (q*q)

def hit {q : Nat} (p : Point q) (l : Line q) : Bool :=
  decide (p.2.val = l.1.val * p.1.val + l.2.val)

theorem noRectangle (q : Nat) : NoRectangle (@hit q) := by
  rintro ⟨x, y⟩ ⟨z, w⟩ ⟨u, a⟩ ⟨v, b⟩
  simp only [hit, decide_eq_true_eq, Prod.mk.injEq]
  intro h₁ h₂ h₃ h₄
  by_cases h : x = z
  · subst z
    exact Or.inl ⟨rfl, Fin.ext (h₁.trans h₃.symm)⟩
  · have he : u.val*x.val + v.val*z.val = v.val*x.val + u.val*z.val := by omega
    have hi := congrArg (fun n : Nat => (n : Int)) he
    simp only [Int.natCast_add, Int.natCast_mul] at hi
    have hz : ((u.val : Int) - v.val) * ((x.val : Int) - z.val) = 0 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    have hu : u = v := by
      rcases Int.mul_eq_zero.mp hz with e | e <;> omega
    subst v
    right
    exact ⟨rfl, Fin.ext (Nat.add_left_cancel (h₁.symm.trans h₂))⟩

def edge {q : Nat} (d : Fin q × Line q) : Edge (@hit q) :=
  ⟨((d.1, ⟨d.2.1.val * d.1.val + d.2.2.val, by
      have h := Nat.mul_lt_mul_of_lt_of_lt d.2.1.isLt d.1.isLt
      have h' := d.2.2.isLt
      omega⟩), d.2), by simp [hit]⟩

def coords {q : Nat} (e : Edge (@hit q)) : Fin q × Line q := (e.val.1.1, e.val.2)

theorem edge_coords {q : Nat} (e : Edge (@hit q)) : edge (coords e) = e := by
  rcases e with ⟨⟨⟨x,y⟩, ⟨u,a⟩⟩, h⟩
  simp only [hit, decide_eq_true_eq] at h
  apply Subtype.ext
  exact Prod.ext (Prod.ext rfl (Fin.ext h.symm)) rfl

def m (q : Nat) := q * (q * (q*q))

theorem m_pos {q : Nat} (hq : 0 < q) : 0 < m q :=
  Nat.mul_pos hq (Nat.mul_pos hq (Nat.mul_pos hq hq))

/-- q⁴ edge names, 2q³ point names and q³ line names. The latter two
    families are private to a slice. There are (k+1) m^k slices. -/
theorem counts {q : Nat} (hq : 0 < q) (k : Nat) :
    HasBCK ((m q)^(k+1) + ((k+1) * (m q)^k) * (q*(2*(q*q)) + q*(q*q)))
      ((k+1) * (m q)^(k+1)) := by
  let p := (Code.fin q).prod (Code.fin (2*(q*q))) hq
  let l := (Code.fin q).prod (Code.fin (q*q)) hq
  let r := ((Code.fin q).prod l hq).byIso coords edge edge_coords (by intro t; rfl)
  exact with_counts (noRectangle q) p l r (m_pos hq) k

/-- Choosing q = 3d makes the total cost of the two endpoint families
    exactly the cost of the shared variables. -/
theorem balanced (k : Nat) :
    let d := k+1
    let M := (m (3*d))^d
    HasBCK (2*M) (d*M) ∧ HasBoolBCK (3*(2*M)) (d*M) := by
  let q := 3*(k+1)
  have hq : 0 < q := by omega
  have hc := counts hq k
  have he : ((k+1) * (m q)^k) * (q*(2*(q*q)) + q*(q*q)) = (m q)^(k+1) := by
    rw [Nat.pow_succ]
    have hcost : (k+1) * (q*(2*(q*q)) + q*(q*q)) = m q := by
      rw [Nat.mul_left_comm q 2, ←Nat.succ_mul 2, Nat.mul_left_comm, ←Nat.mul_assoc]
      rfl
    rw [Nat.mul_comm (k+1), Nat.mul_assoc, hcost]
  rw [he, ←Nat.two_mul] at hc
  exact ⟨hc, toBool hc⟩

end Grid

/-- Both ratios t/n and t/(3n) exceed any prescribed natural bound,
    simultaneously, beyond any prescribed number of variables. -/
theorem unbounded (C N₀ : Nat) :
    ∃ n t : Nat, N₀ < n ∧ C*n < t ∧ C*(3*n) < t ∧ NR n t ∧ NRBits (3*n) t := by
  let k := 6*C+N₀
  let d := k+1
  let q := 3*d
  let M := (Grid.m q)^d
  have hd : 0 < d := by omega
  have hq : 0 < q := by omega
  have hp : 0 < M := Nat.pow_pos (Grid.m_pos hq)
  have h₁ : q ≤ Grid.m q :=
    Nat.le_mul_of_pos_right q (Nat.mul_pos hq (Nat.mul_pos hq hq))
  have h₂ : Grid.m q ≤ M := Nat.le_pow hd
  have h₃ : (C*2)*M < d*M := Nat.mul_lt_mul_of_pos_right (by omega) hp
  have h₄ : (C*(3*2))*M < d*M := Nat.mul_lt_mul_of_pos_right (by omega) hp
  obtain ⟨hg, hb⟩ := Grid.balanced k
  refine ⟨2*M, d*M, ?_, ?_, ?_, to_NR hg, to_NRBits hb⟩
  · omega
  · exact Nat.mul_assoc C 2 M ▸ h₃
  · simpa only [Nat.mul_assoc] using h₄

theorem not_linear : ¬ ∃ C N₀ : Nat, ∀ n t : Nat, N₀ < n → NR n t → t ≤ C*n := by
  rintro ⟨C, N₀, h⟩
  obtain ⟨n, t, hn, ht, _, hw, _⟩ := unbounded C N₀
  exact Nat.not_le_of_gt ht (h n t hn hw)

theorem bool_not_linear :
    ¬ ∃ C N₀ : Nat, ∀ n t : Nat, N₀ < n → NRBits n t → t ≤ C*n := by
  rintro ⟨C, N₀, h⟩
  obtain ⟨n, t, hn, _, ht, _, hw⟩ := unbounded C N₀
  exact Nat.not_le_of_gt ht (h (3*n) t (by omega) hw)

#print axioms affine_counts
#print axioms Grid.noRectangle
#print axioms Grid.edge_coords
#print axioms Grid.counts
#print axioms Grid.balanced
#print axioms unbounded
#print axioms not_linear
#print axioms bool_not_linear

end BCK
