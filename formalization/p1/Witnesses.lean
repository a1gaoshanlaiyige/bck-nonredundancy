import Parabolas

/-!
# P₁ witnesses: one compatible assignment for all edges and vertices

Eight entries are in row order, with the last position of row three erased.
The first argument of each edge variable is the endpoint where a horizontal
or vertical addition starts. In particular the BY edge starts at B, not Y.
-/

namespace P1
open Lean.Grind

abbrev Eight (D : Type) := D × D × D × D × D × D × D × D
abbrev Word := Eight Bool

def evaluate {D : Type} (σ : D → Bool) : Eight D → Word
  | (x,a,s,b,y,u,w,v) => (σ x, σ a, σ s, σ b, σ y, σ u, σ w, σ v)

abbrev target : Word := (true,false,false, false,true,false, false,false)

/-- The five other punctured permutations. -/
abbrev P (z : Word) : Prop :=
  z = (true,false,false, false,false,true, false,true) ∨
  z = (false,true,false, true,false,false, false,false) ∨
  z = (false,true,false, false,false,true, true,false) ∨
  z = (false,false,true, true,false,false, false,true) ∨
  z = (false,false,true, false,true,false, true,false)

abbrev Q (z : Word) : Prop := z = target ∨ P z

set_option synthInstance.maxSize 1024 in
local instance wordDec : DecidableEq Word := inferInstance

theorem target_bad : ¬ P target := by decide

/-- Independent description by the three columns occupied by the ones. -/
abbrev erased (i j k : Fin 3) : Word :=
  (decide (i = 0), decide (i = 1), decide (i = 2),
   decide (j = 0), decide (j = 1), decide (j = 2),
   decide (k = 0), decide (k = 1))

theorem erased_check : ∀ i j k : Fin 3,
    (Q (erased i j k) ↔ i ≠ j ∧ j ≠ k ∧ i ≠ k) ∧
    (erased i j k = target ↔ i = 0 ∧ j = 1 ∧ k = 2) := by decide

theorem all_erased (z : Word) (h : Q z) :
    ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ z = erased i j k := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def edgeBit (a b : Bool) := !(a || b)
def complete (x a b y : Bool) : Word :=
  (x,a,edgeBit x a, b,y,edgeBit b y, edgeBit x b,edgeBit a y)

/-- Local extension of every independent hitting set, checked on all 16
    corner patterns. No choices are made at the level of a square. -/
theorem corner_table : ∀ x a b y : Bool,
    (x = true → a = false ∧ b = false) →
    (y = true → a = false ∧ b = false) →
    (x = true ∨ y = true ∨ a = true ∨ b = true) →
    ((x = true ∧ y = true) → complete x a b y = target) ∧
    (¬(x = true ∧ y = true) → P (complete x a b y)) := by decide

/-- Four classes of vertex bits, and four classes of side bits. -/
abbrev Variable (K : Type) :=
  (Fin 4 × Vertex K) ⊕ (Fin 4 × Vertex K × K)

variable {K : Type} [CommRing K]

def tuple (c : Cell K) : Eight (Variable K) :=
  (.inl (0,X c), .inl (1,A c), .inr (0,X c,c.2.1),
   .inl (2,B c), .inl (3,Y c), .inr (1,B c,c.2.1),
   .inr (2,X c,c.2.2), .inr (3,A c,c.2.2))

variable [DecidableEq K]

/-- Tests compute the putative parameter using the coordinate not shared
    between the two parabolas. -/
def touchesH (p q : Vertex K) := decide (H p (q.1 - p.1) = q)
def touchesV (p q : Vertex K) := decide (V p (q.2.2 - p.2.2) = q)

theorem htest (p : Vertex K) (r : K) : touchesH p (H p r) = true := by
  have eq : (H p r).1 - p.1 = r := by simp only [H]; grind
  simp only [touchesH, eq, decide_eq_true_eq]

theorem vtest (p : Vertex K) (s : K) : touchesV p (V p s) = true := by
  have eq : (V p s).2.2 - p.2.2 = s := by simp only [V]; grind
  simp only [touchesV, eq, decide_eq_true_eq]

def chooseX (t : Cell K) (p : Vertex K) := decide (p = X t)
def chooseY (t : Cell K) (p : Vertex K) := decide (p = Y t)
def chooseA (t : Cell K) (p : Vertex K) := !(touchesH (X t) p || touchesV p (Y t))
def chooseB (t : Cell K) (p : Vertex K) := !(touchesV (X t) p || touchesH p (Y t))

def assignment (t : Cell K) : Variable K → Bool
  | .inl (i,p) =>
    if i = 0 then chooseX t p else if i = 1 then chooseA t p
    else if i = 2 then chooseB t p else chooseY t p
  | .inr (i,p,r) =>
    if i = 0 then edgeBit (chooseX t p) (chooseA t (H p r))
    else if i = 1 then edgeBit (chooseB t p) (chooseY t (H p r))
    else if i = 2 then edgeBit (chooseX t p) (chooseB t (V p r))
    else edgeBit (chooseA t p) (chooseY t (V p r))

theorem on_square (t c : Cell K) : evaluate (assignment t) (tuple c) =
    complete (chooseX t (X c)) (chooseA t (A c)) (chooseB t (B c)) (chooseY t (Y c)) := by
  change (_,_,_, _,_,edgeBit (chooseB t (B c)) (chooseY t (H (B c) c.2.1)), _,_) = _
  rw [by_edge]
  rfl

theorem independentX (c t : Cell K) (h : chooseX t (X c) = true) :
    chooseA t (A c) = false ∧ chooseB t (B c) = false := by
  simp only [chooseX, decide_eq_true_eq] at h
  rw [chooseA, chooseB, ← h]
  simp [A, B, X, htest, vtest]

theorem independentY (c t : Cell K) (h : chooseY t (Y c) = true) :
    chooseA t (A c) = false ∧ chooseB t (B c) = false := by
  simp only [chooseY, decide_eq_true_eq] at h
  rw [chooseA, chooseB, ← h]
  have h₁ : touchesV (A c) (Y c) = true := vtest (A c) c.2.2
  have h₂ : touchesH (B c) (Y c) = true := by rw [← by_edge]; exact htest _ _
  simp [h₁, h₂]

theorem hit (hs : Sidon K) (c t : Cell K) :
    chooseX t (X c) = true ∨ chooseY t (Y c) = true ∨
    chooseA t (A c) = true ∨ chooseB t (B c) = true := by
  by_cases ha : chooseA t (A c) = true
  · exact Or.inr (Or.inr (Or.inl ha))
  by_cases hb : chooseB t (B c) = true
  · exact Or.inr (Or.inr (Or.inr hb))
  simp [chooseA, chooseB, touchesH, touchesV] at ha hb
  have hp := forced hs (c := c) (t := t)
    ((Decidable.or_iff_not_imp_left.mpr ha).imp (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩))
    ((Decidable.or_iff_not_imp_left.mpr hb).imp (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩))
  simp only [chooseX, chooseY, decide_eq_true_eq]
  exact hp.imp_right Or.inl

theorem private_square (hs : Sidon K) (t c : Cell K) :
    (c = t → evaluate (assignment t) (tuple c) = target) ∧
    (c ≠ t → P (evaluate (assignment t) (tuple c))) := by
  rw [on_square]
  have hw := corner_table _ _ _ _ (independentX c t) (independentY c t) (hit hs c t)
  constructor
  · rintro rfl
    apply hw.1
    simp [chooseX, chooseY]
  · intro h
    apply hw.2
    simp only [chooseX, chooseY, decide_eq_true_eq]
    exact fun e => h (opposite e.1 e.2)

#print axioms erased_check
#print axioms all_erased
#print axioms corner_table
#print axioms private_square

end P1
