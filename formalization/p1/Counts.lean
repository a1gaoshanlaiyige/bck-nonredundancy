import Witnesses

/-!
# Exact counts for the double parabola, with the optional switch

A Code V n explicitly numbers V by Fin n, including both inverse laws.
The only algebraic input of the generic construction is Sidon. The theorems
q3 and q5 at the end have no parameters.
-/

namespace P1
open Lean.Grind

structure Code (V : Type) (n : Nat) where
  enc : V → Fin n
  dec : Fin n → V
  dec_enc : ∀ v, dec (enc v) = v
  enc_dec : ∀ j, enc (dec j) = j

namespace Code
variable {U V : Type} {m n : Nat}

def fin (n : Nat) : Code (Fin n) n := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def byIso (c : Code U m) (f : V → U) (g : U → V)
    (hf : ∀ v, g (f v) = v) (hg : ∀ u, f (g u) = u) : Code V m where
  enc v := c.enc (f v)
  dec i := g (c.dec i)
  dec_enc v := by rw [c.dec_enc, hf]
  enc_dec i := by rw [hg, c.enc_dec]

def resize (c : Code U m) (h : m = n) : Code U n := h ▸ c

def sum (c : Code U m) (d : Code V n) : Code (U ⊕ V) (m+n) where
  enc z := match z with
    | .inl x => Fin.castAdd n (c.enc x)
    | .inr y => Fin.natAdd m (d.enc y)
  dec := Fin.addCases (fun i => .inl (c.dec i)) (fun j => .inr (d.dec j))
  dec_enc := by
    intro z
    cases z <;> simp [Fin.addCases_left, Fin.addCases_right, c.dec_enc, d.dec_enc]
  enc_dec := by
    intro i
    induction i using Fin.addCases <;>
      simp [Fin.addCases_left, Fin.addCases_right, c.enc_dec, d.enc_dec]

def prodFin (m n : Nat) (hm : 0 < m) : Code (Fin m × Fin n) (m*n) where
  enc z := ⟨z.1.val + m*z.2.val, by
    have h : m * (z.2.val+1) ≤ m*n := Nat.mul_le_mul_left m z.2.isLt
    rw [Nat.mul_add, Nat.mul_one] at h
    omega⟩
  dec i := (⟨i.val % m, Nat.mod_lt _ hm⟩,
            ⟨i.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm m n))⟩)
  dec_enc z := by
    apply Prod.ext <;> apply Fin.ext
    · exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt z.1.isLt)
    · change (z.1.val + m * z.2.val) / m = z.2.val
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt z.1.isLt, Nat.zero_add]
  enc_dec i := Fin.ext (Nat.mod_add_div _ _)

def prod (c : Code U m) (d : Code V n) (hm : 0 < m) : Code (U × V) (m*n) :=
  (prodFin m n hm).byIso (fun z => (c.enc z.1, d.enc z.2))
    (fun z => (c.dec z.1, d.dec z.2))
    (by intro z; simp [c.dec_enc, d.dec_enc]) (by intro z; simp [c.enc_dec, d.enc_dec])

end Code

def mapEight {U V : Type} (f : U → V) : Eight U → Eight V
  | (x,a,s,b,y,u,w,v) => (f x, f a, f s, f b, f y, f u, f w, f v)

theorem evaluate_map {U V : Type} (f : U → V) (σ : V → Bool) (c : Eight U) :
    evaluate σ (mapEight f c) = evaluate (fun i => σ (f i)) c := rfl

def Relative (n t : Nat) : Prop :=
  ∃ f : Fin t → Eight (Fin n), ∀ i, ∃ σ : Fin n → Bool, ∀ c,
    (c = i → evaluate σ (f c) = target) ∧
    (c ≠ i → P (evaluate σ (f c)))

def Ordinary (n t : Nat) : Prop :=
  ∃ f : Fin t → Eight (Fin n), ∀ i, ∃ σ : Fin n → Bool, ∀ c,
    P (evaluate σ (f c)) ↔ c ≠ i

theorem ordinary {n t : Nat} (h : Relative n t) : Ordinary n t := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, ?_⟩
  intro i
  obtain ⟨σ, hw⟩ := hf i
  refine ⟨σ, fun c => ⟨fun hp e => ?_, (hw c).2⟩⟩
  rw [(hw c).1 e] at hp
  exact target_bad hp

def R (z : Word) (b : Bool) := (P z ∧ b = false) ∨ (Q z ∧ b = true)

def Switched (n t : Nat) : Prop :=
  ∃ f : Fin t → Eight (Fin n) × Fin n, ∀ i, ∃ σ : Fin n → Bool, ∀ c,
    R (evaluate σ (f c).1) (σ (f c).2) ↔ c ≠ i

theorem switch_test {I J : Type} [DecidableEq J] (z : Word) (c i : I) (d j : J)
    (h₁ : c = i → z = target) (h₂ : c ≠ i → P z) :
    R z (decide (d ≠ j)) ↔ (c, d) ≠ (i, j) := by
  by_cases hc : c = i
  · subst c
    rw [h₁ rfl]
    simp [R, Q, target_bad]
  · have hp := h₂ hc
    by_cases e : d = j <;> simp [R, Q, hp, e, hc]

/-- One new switch variable per switch index; no consistency constraints. -/
theorem switches {n t : Nat} (h : Relative n t) (s : Nat) (ht : 0 < t) :
    Switched (n+s) (t*s) := by
  obtain ⟨f, hf⟩ := h
  let nv := (Code.fin n).sum (Code.fin s)
  let nt := (Code.fin t).prod (Code.fin s) ht
  let base : Fin n → Fin (n+s) := fun x => nv.enc (.inl x)
  let tag : Fin s → Fin (n+s) := fun x => nv.enc (.inr x)
  refine ⟨fun c => (mapEight base (f (nt.dec c).1), tag (nt.dec c).2), ?_⟩
  intro i
  obtain ⟨σ, hw⟩ := hf (nt.dec i).1
  let ext : (Fin n ⊕ Fin s) → Bool :=
    Sum.elim σ (fun d => decide (d ≠ (nt.dec i).2))
  refine ⟨fun a => ext (nv.dec a), ?_⟩
  intro c
  have he : nt.dec c = nt.dec i ↔ c = i := by
    constructor
    · intro eq
      simpa only [nt.enc_dec] using congrArg nt.enc eq
    · exact congrArg nt.dec
  simp only [evaluate_map, base, tag, nv.dec_enc]
  simp only [Ne, ← he]
  exact switch_test _ _ _ (nt.dec c).2 (nt.dec i).2 (hw (nt.dec c).1).1 (hw (nt.dec c).1).2

theorem numbered {K : Type} [CommRing K] [DecidableEq K] (hs : Sidon K)
    {n t : Nat} (v : Code (Variable K) n) (u : Code (Cell K) t) :
    Relative n t := by
  refine ⟨fun c => mapEight v.enc (tuple (u.dec c)), ?_⟩
  intro i
  refine ⟨fun j => assignment (u.dec i) (v.dec j), ?_⟩
  intro c
  have he : u.dec c = u.dec i ↔ c = i := by
    constructor
    · intro eq
      simpa only [u.enc_dec] using congrArg u.enc eq
    · exact congrArg u.dec
  simp only [evaluate_map, v.dec_enc]
  have hw := private_square hs (u.dec i) (u.dec c)
  simp only [Ne, he] at hw
  exact hw

/-- n = 4q⁴+4q³, t = q⁵. No asymptotic rounding is used. -/
theorem counts {K : Type} [CommRing K] [DecidableEq K] (hs : Sidon K)
    {q : Nat} (c : Code K q) (hp : 0 < q) :
    Relative (4*q^4+4*q^3) (q^5) := by
  let pair := c.prod c hp
  let vert := c.prod pair hp
  have hv : 0 < q*(q*q) := Nat.mul_pos hp (Nat.mul_pos hp hp)
  let side := vert.prod c hv
  let four := Code.fin 4
  let vars := (four.prod vert (by decide)).sum (four.prod side (by decide))
  let cells := vert.prod pair hv
  apply numbered hs (vars.resize ?_) (cells.resize ?_)
  · simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [Nat.add_comm]
    ac_rfl
  · simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    ac_rfl

theorem odd_field {K : Type} [Field K] [DecidableEq K] (h : (2 : K) ≠ 0)
    {q : Nat} (c : Code K q) (hp : 0 < q) :
    Relative (4*q^4+4*q^3) (q^5) := counts (field_sidon h) c hp

theorem q3 : Relative 432 243 := counts sidon3 (Code.fin 3) (by decide)
theorem q5 : Relative 3000 3125 := counts sidon5 (Code.fin 5) (by decide)
theorem q5_ordinary : Ordinary 3000 3125 := ordinary q5
theorem q5_switched : Switched 5400 7500000 := switches q5 2400 (by decide)

#print axioms ordinary
#print axioms switches
#print axioms counts
#print axioms odd_field
#print axioms q3
#print axioms q5
#print axioms q5_ordinary
#print axioms q5_switched

end P1
