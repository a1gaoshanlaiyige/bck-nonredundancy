import Std

/-!
# The two C₆ tables for “BCK non-redundancy is not linear”, §§3–4

Colours, cycle indices, states and completion rows have finite types. All tables
are read from left to right, starting at zero. Only the *input* tables and the
choice of a completion row are supplied; correctness, the wrap-around edges and
coverage of all ten rows are checked by reduction in Lean.
-/

namespace BCK.Cycles

abbrev Colour := Fin 3
abbrev Pos := Fin 6
abbrev Mask := Fin 8
abbrev Row := Fin 10
abbrev Word := Pos → Colour

/-- Exactly the five permitted ordered triples, not just distinctness. -/
abbrev Good (a b c : Colour) : Prop :=
  (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨
  (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨
  (a = 2 ∧ b = 1 ∧ c = 0)

abbrev Target (a b c : Colour) : Prop := a = 0 ∧ b = 1 ∧ c = 2

/-- Left endpoints are even; edge 5 goes from vertex 5 back to vertex 0. -/
def left (t : Pos) : Pos := if t.val % 2 = 0 then t else t + 1
def right (t : Pos) : Pos := if t.val % 2 = 0 then t + 1 else t

def six {α : Type} (a b c d e f : α) (i : Pos) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

def eight {α : Type} (a b c d e f g h : α) (i : Mask) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g
  | _ => h

def P (t : Pos) : Mask → Colour :=
  match t.val with
  | 0 => eight 0 0 2 1 1 2 2 2
  | 1 => eight 2 2 1 2 2 1 1 1
  | 2 => eight 1 0 2 0 1 2 2 2
  | 3 => eight 0 2 0 2 0 0 0 0
  | 4 => eight 2 1 2 1 2 2 2 2
  | _ => eight 1 2 1 2 0 0 0 0

def Q (t : Pos) : Mask → Colour :=
  match t.val with
  | 0 => eight 1 1 0 0 0 0 0 0
  | 1 => eight 0 1 0 1 0 0 0 0
  | 2 => eight 2 1 1 1 2 1 1 1
  | 3 => eight 1 0 1 0 1 1 1 1
  | 4 => eight 0 0 0 0 1 1 1 1
  | _ => eight 2 1 0 0 2 1 1 1

def r : Pos → Mask := six 0 1 3 2 6 4

def merge (x y : Mask) : Mask :=
  ⟨(x.val ||| y.val) % 8, Nat.mod_lt _ (by decide)⟩

/-- Reduction mod 8 in the type conversion never changes the bitwise OR. -/
theorem merge_val : ∀ x y : Mask, (merge x y).val = (x.val ||| y.val) := by decide

theorem merge_zero : ∀ x y : Mask, merge x y = 0 ↔ x = 0 ∧ y = 0 := by decide
theorem r_zero : ∀ u : Pos, r u = 0 ↔ u = 0 := by decide

/-- All 48 primary tests. -/
theorem primary : ∀ (t : Pos) (s : Mask),
    if t = 5 ∧ s = 0 then Target (P (left t) s) (P (right t) s) (Q t s)
    else Good (P (left t) s) (P (right t) s) (Q t s) := by decide

/-- Edge and vertex words from the second table, in lexicographic edge order. -/
def edgeWord (d : Row) : Word :=
  match d.val with
  | 0 => six 0 0 0 0 0 0
  | 1 => six 0 0 0 0 1 1
  | 2 => six 0 1 1 0 0 0
  | 3 => six 1 0 0 1 1 1
  | 4 => six 1 1 0 0 0 0
  | 5 => six 1 1 0 0 1 1
  | 6 => six 1 1 1 1 0 0
  | 7 => six 1 1 1 1 1 1
  | 8 => six 2 1 0 0 1 2
  | _ => six 2 1 1 1 1 2

def vertexWord (d : Row) : Word :=
  match d.val with
  | 0 => six 1 2 1 2 1 2
  | 1 => six 2 1 2 1 2 0
  | 2 => six 1 2 0 2 1 2
  | 3 => six 0 2 1 2 0 2
  | 4 => six 2 0 2 1 2 1
  | 5 => six 2 0 2 1 2 0
  | 6 => six 2 0 2 0 2 1
  | 7 => six 0 2 0 2 0 2
  | 8 => six 1 0 2 1 2 0
  | _ => six 1 0 2 0 2 0

def lookup (t : Pos) : Mask → Row :=
  match t.val with
  | 0 => eight 4 4 0 0 0 0 0 0
  | 1 => eight 2 6 2 6 0 0 0 0
  | 2 => eight 9 7 7 7 9 7 7 7
  | 3 => eight 3 1 3 1 7 7 7 7
  | 4 => eight 1 1 1 1 7 7 7 7
  | _ => eight 8 5 1 1 9 7 7 7

/-- Every displayed row is needed; no duplicate edge words occur. -/
theorem coverage : ∀ d : Row, ∃ t : Pos, ∃ b : Mask, lookup t b = d := by decide
theorem distinct : ∀ i j : Row, i ≠ j → ∃ u : Pos, edgeWord i u ≠ edgeWord j u := by
  decide

set_option maxHeartbeats 4000000 in
theorem prescription : ∀ (t : Pos) (b : Mask) (u : Pos),
    edgeWord (lookup t b) u = Q t (merge b (r u)) := by decide

theorem table : ∀ (d : Row) (u : Pos),
    Good (vertexWord d (left u)) (vertexWord d (right u)) (edgeWord d u) := by
  decide

/-- All 288 secondary tests with the prescribed third colour. The same
    vertex word works simultaneously for the six edges. -/
theorem secondary (t : Pos) (b : Mask) (u : Pos) :
    Good (vertexWord (lookup t b) (left u)) (vertexWord (lookup t b) (right u))
         (Q t (merge b (r u))) := by
  rw [← prescription t b u]
  exact table (lookup t b) u

#print axioms primary
#print axioms merge_val
#print axioms merge_zero
#print axioms r_zero
#print axioms coverage
#print axioms distinct
#print axioms prescription
#print axioms table
#print axioms secondary

end BCK.Cycles
