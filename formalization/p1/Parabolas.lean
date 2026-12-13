import Std

/-!
# Two parabolas for the punctured identity: the square condition

Only the four-variable Sidon test below uses the particular coefficient
ring. We prove the test over every field where 2 is nonzero. For the small
examples we check the test by reduction directly on Fin 3 and Fin 5.
-/

namespace P1
open Lean.Grind

abbrev Sidon (K : Type) [CommRing K] : Prop :=
  ∀ a b c d : K, a + b = c + d → a*a + b*b = c*c + d*d → a = c ∨ a = d

theorem field_sidon {K : Type} [Field K] (h : (2 : K) ≠ 0) : Sidon K := by
  intro a b c d hp hs
  by_cases hc : a = c
  · exact Or.inl hc
  · have hn : a - c ≠ 0 := by grind
    have he : 2 * (a-c) * (a-d) = 0 := by grind
    have hi := Field.mul_inv_cancel h
    have hj := Field.mul_inv_cancel hn
    have hw : a-d = 0 := by
      calc
        a - d = (2 * (a-c) * (a-d)) * (2 : K)⁻¹ * (a-c)⁻¹ := by grind
        _ = 0 := by rw [he, Semiring.zero_mul, Semiring.zero_mul]
    exact Or.inr (by grind)

theorem sidon3 : Sidon (Fin 3) := by decide

set_option maxHeartbeats 4000000 in
theorem sidon5 : Sidon (Fin 5) := by decide

abbrev Vertex (K : Type) := K × K × K
abbrev Cell (K : Type) := Vertex K × K × K

variable {K : Type} [CommRing K]

def H (g : Vertex K) (r : K) : Vertex K := (g.1 + r, g.2.1 + r*r, g.2.2)
def V (g : Vertex K) (s : K) : Vertex K := (g.1, g.2.1 + s*s, g.2.2 + s)

def X (c : Cell K) := c.1
def A (c : Cell K) := H c.1 c.2.1
def B (c : Cell K) := V c.1 c.2.2
def Y (c : Cell K) := V (A c) c.2.2

theorem by_edge (c : Cell K) : H (B c) c.2.1 = Y c := by
  simp only [Y, A, B, H, V, Prod.mk.injEq]
  grind

theorem opposite {c t : Cell K} (hx : X c = X t) (hy : Y c = Y t) : c = t := by
  rcases c with ⟨⟨x, y, z⟩, r, s⟩
  rcases t with ⟨⟨u, v, w⟩, h, k⟩
  simp only [X, Y, A, H, V, Prod.mk.injEq] at *
  grind

/-- If the two lateral corners of c are both near the X-corner of t,
    the squares share that corner. -/
theorem nearX {c t : Cell K} {i j : K}
    (ha : H (X t) i = A c) (hb : V (X t) j = B c) : X c = X t := by
  rcases c with ⟨⟨x, y, z⟩, r, s⟩
  rcases t with ⟨⟨u, v, w⟩, h, k⟩
  simp only [X, A, B, H, V, Prod.mk.injEq] at *
  grind

theorem nearY {c t : Cell K} {i j : K}
    (ha : V (A c) i = Y t) (hb : H (B c) j = Y t) : Y c = Y t := by
  rcases c with ⟨⟨x, y, z⟩, r, s⟩
  rcases t with ⟨⟨u, v, w⟩, h, k⟩
  simp only [Y, A, B, H, V, Prod.mk.injEq] at *
  grind

/-- The two horizontal incidences in the mixed case force one of
    the opposite corners. -/
theorem mixedH (hs : Sidon K) {c t : Cell K} {i j : K}
    (ha : H (X t) i = A c) (hb : H (B c) j = Y t) : X c = X t ∨ Y c = Y t := by
  rcases c with ⟨⟨x, y, z⟩, r, s⟩
  rcases t with ⟨⟨u, v, w⟩, h, k⟩
  simp only [X, A, B, Y, H, V, Prod.mk.injEq] at ha hb ⊢
  have hpair := hs i j r h (by grind) (by grind)
  grind

theorem mixedV (hs : Sidon K) {c t : Cell K} {i j : K}
    (ha : V (A c) i = Y t) (hb : V (X t) j = B c) : X c = X t ∨ Y c = Y t := by
  rcases c with ⟨⟨x, y, z⟩, r, s⟩
  rcases t with ⟨⟨u, v, w⟩, h, k⟩
  simp only [X, A, B, Y, H, V, Prod.mk.injEq] at ha hb ⊢
  have hpair := hs j i s k (by grind) (by grind)
  grind

theorem forced (hs : Sidon K) {c t : Cell K}
    (ha : (∃ i, H (X t) i = A c) ∨ (∃ i, V (A c) i = Y t))
    (hb : (∃ j, V (X t) j = B c) ∨ (∃ j, H (B c) j = Y t)) :
    X c = X t ∨ Y c = Y t := by
  rcases ha with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases hb with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact Or.inl (nearX hi hj)
  · exact mixedH hs hi hj
  · exact mixedV hs hi hj
  · exact Or.inr (nearY hi hj)

#print axioms field_sidon
#print axioms sidon3
#print axioms sidon5
#print axioms opposite
#print axioms forced

end P1
