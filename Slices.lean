import C6

/-!
# From the two cycles to arbitrary finite products of four-cycle-free graphs

This is the witness part of §§2–4 of “BCK non-redundancy is not linear”.
There are no assumptions about the existence of colourings. The only graph
hypothesis is the explicit no-rectangle property below.
-/

namespace BCK.Slices
open BCK.Cycles

variable {A B : Type} [DecidableEq A] [DecidableEq B]

/-- The two vertex types are separate; an edge is determined by its endpoints. -/
abbrev Edge (G : A → B → Bool) := { p : A × B // G p.1 p.2 = true }

def NoRectangle (G : A → B → Bool) : Prop :=
  ∀ a a' b b', G a b → G a b' → G a' b → G a' b' → a = a' ∨ b = b'

variable {G : A → B → Bool}

/- From the distinguished edge (a₀,b₀), fold its endpoints to 0 and 5.
   The other neighbours of b₀ and a₀ go to 4 and 1. The remaining vertices
   go to 2 and 3. The only problem would be an edge joining 4 to 1. -/
def foldA (d : Edge G) (a : A) : Pos :=
  if a = d.val.1 then 0 else if G a d.val.2 then 4 else 2

def foldB (d : Edge G) (b : B) : Pos :=
  if b = d.val.2 then 5 else if G d.val.1 b then 1 else 3

def index (d e : Edge G) : Pos :=
  if e.val.1 = d.val.1 then
    if e.val.2 = d.val.2 then 5 else 0
  else if e.val.2 = d.val.2 then 4
  else if G e.val.1 d.val.2 then 3
  else if G d.val.1 e.val.2 then 1 else 2

theorem index_five (d e : Edge G) : index d e = 5 ↔ e = d := by
  constructor
  · intro h
    unfold index at h
    split at h
    · rename_i ha
      split at h
      · rename_i hb
        exact Subtype.ext (Prod.ext ha hb)
      · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · split at h <;> contradiction
  · rintro rfl
    simp [index]

theorem fold_spec (hg : NoRectangle G) (d e : Edge G) :
    foldA d e.val.1 = left (index d e) ∧ foldB d e.val.2 = right (index d e) := by
  have he := e.property
  by_cases ha : e.val.1 = d.val.1
  · rw [ha] at he
    by_cases hb : e.val.2 = d.val.2
    · simp only [foldA, foldB, index, if_pos ha, if_pos hb]; decide
    · simp only [foldA, foldB, index, if_pos ha, if_neg hb, if_pos he]; decide
  · by_cases hb : e.val.2 = d.val.2
    · rw [hb] at he
      simp only [foldA, foldB, index, if_neg ha, if_pos hb, if_pos he]; decide
    · by_cases hx : G e.val.1 d.val.2 = true
      · have hy : ¬ G d.val.1 e.val.2 = true :=
          fun hy => (hg _ _ _ _ he hx hy d.property).elim ha hb
        simp only [foldA, foldB, index, if_neg ha, if_neg hb, if_pos hx, if_neg hy]; decide
      · by_cases hy : G d.val.1 e.val.2 = true
        · simp only [foldA, foldB, index, if_neg ha, if_neg hb, if_neg hx, if_pos hy]; decide
        · simp only [foldA, foldB, index, if_neg ha, if_neg hb, if_neg hx, if_neg hy]; decide

/-- Reflection for the other coordinates: edge 5 becomes edge 0. -/
def flipV : Pos → Pos := six 0 5 4 3 2 1
def flipE : Pos → Pos := six 5 4 3 2 1 0

theorem flipped : ∀ t : Pos, flipV (left t) = left (flipE t) ∧
    flipV (right t) = right (flipE t) ∧ (flipE t = 0 ↔ t = 5) := by decide

theorem or_zero_left : ∀ x : Mask, merge 0 x = x := by decide
theorem or_left : ∀ x y : Mask, merge x y = merge y x := by decide
theorem or_dup : ∀ x y : Mask, merge x (merge y x) = merge y x := by decide
set_option maxHeartbeats 1000000 in
theorem or_swap : ∀ x y z : Mask, merge x (merge y z) = merge (merge x y) z := by
  decide

variable {I : Type}
def total (L : List I) (f : I → Mask) : Mask := L.foldr (fun j z => merge (f j) z) 0

theorem total_zero (L : List I) (f : I → Mask) :
    total L f = 0 ↔ ∀ j ∈ L, f j = 0 := by
  induction L with
  | nil => simp [total]
  | cons a L ih =>
    change merge (f a) (total L f) = 0 ↔ _
    rw [merge_zero, ih]
    simp

/-- Remove a single coordinate, even if the enumerating list has repeats. -/
theorem total_peel [DecidableEq I] (L : List I) (f g : I → Mask) (j : I) (hj : j ∈ L)
    (hz : g j = 0) (he : ∀ k, k ≠ j → f k = g k) :
    total L f = merge (total L g) (f j) := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    change merge (f a) (total L f) = merge (merge (g a) (total L g)) (f j)
    by_cases h : a = j
    · subst a
      rw [hz, or_zero_left]
      by_cases ht : j ∈ L
      · rw [ih ht, or_dup]
      · have eq : total L f = total L g := by
          clear hj ih
          induction L with
          | nil => rfl
          | cons a L hL =>
            simp at ht
            change merge (f a) (total L f) = merge (g a) (total L g)
            rw [he a (Ne.symm ht.1), hL ht.2]
        rw [eq, or_left]
    · have ht : j ∈ L := (List.mem_cons.mp hj).resolve_left (Ne.symm h)
      rw [ih ht, he a h, or_swap]

variable [DecidableEq I]

/-- A slice is indexed by all coordinates *other* than its own. -/
abbrev Context (G : A → B → Bool) (j : I) := {k : I // k ≠ j} → Edge G

def dropCoord (j : I) (e : I → Edge G) : Context G j := fun k => e k.val

def fill (d : I → Edge G) (j : I) (q : Context G j) (k : I) : Edge G :=
  if h : k = j then d j else q ⟨k, h⟩

omit [DecidableEq A] [DecidableEq B] in
theorem fill_dropCoord (d e : I → Edge G) (j k : I) (hk : k ≠ j) :
    fill d j (dropCoord j e) k = e k := by simp [fill, dropCoord, hk]

def masks (i : I) (d e : I → Edge G) (j : I) : Mask :=
  if j = i then 0 else r (flipE (index (d j) (e j)))

theorem split_mask (L : List I) (i : I) (d e : I → Edge G) (j : I) (hj : j ∈ L) :
    total L (masks i d e) =
      merge (total L (masks i d (fill d j (dropCoord j e)))) (masks i d e j) := by
  apply total_peel L _ _ j hj
  · by_cases h : j = i
    · simp [masks, h]
    · simp only [masks, if_neg h, r_zero, (flipped _).2.2, index_five]
      simp [fill]
  · intro k hk
    simp only [masks, fill_dropCoord d e j k hk]

theorem exception (L : List I) (hall : ∀ k, k ∈ L) (i : I) (d e : I → Edge G) :
    (index (d i) (e i) = 5 ∧ total L (masks i d e) = 0) ↔ e = d := by
  rw [index_five, total_zero]
  constructor
  · rintro ⟨hi, h⟩
    funext j
    by_cases hj : j = i
    · exact hj.symm ▸ hi
    · have hm := h j (hall j)
      simp only [masks, if_neg hj, r_zero, (flipped _).2.2, index_five] at hm
      exact hm
  · rintro rfl
    refine ⟨rfl, fun j _ => ?_⟩
    by_cases hj : j = i
    · simp [masks, hj]
    · simp only [masks, if_neg hj, r_zero, (flipped _).2.2, index_five]

/-- A single third colour shared by *all* dimensions. -/
def shared (L : List I) (i : I) (d e : I → Edge G) : Colour :=
  Q (index (d i) (e i)) (total L (masks i d e))

/-- A private vertex word of the whole slice; its arguments have no slot
    for the edge varying inside that slice. -/
def colouring (L : List I) (i : I) (d : I → Edge G) (j : I)
    (q : Context G j) (a : Pos) : Colour :=
  let z := fill d j q
  let b := total L (masks i d z)
  if j = i then P a b
  else vertexWord (lookup (index (d i) (z i)) b) (flipV a)

def Correct (hit : Prop) (a b c : Colour) : Prop :=
  (hit → Target a b c) ∧ (¬hit → Good a b c)

theorem sliced (L : List I) (hall : ∀ k, k ∈ L)
    (i : I) (d : I → Edge G) (j : I) (e : I → Edge G) :
    Correct (j = i ∧ e = d)
      (colouring L i d j (dropCoord j e) (left (index (d j) (e j))))
      (colouring L i d j (dropCoord j e) (right (index (d j) (e j))))
      (shared L i d e) := by
  have hs := split_mask L i d e j (hall j)
  by_cases hji : j = i
  · subst j
    have hm : masks i d e i = 0 := by simp [masks]
    rw [hm, or_left, or_zero_left] at hs
    simp only [colouring, ← hs, shared, true_and]
    have hp := primary (index (d i) (e i)) (total L (masks i d e))
    rw [← exception L hall i d e]
    split at hp
    · exact ⟨fun _ => hp, fun hn => False.elim (hn (by assumption))⟩
    · rename_i hbad
      exact ⟨fun hy => False.elim (hbad hy), fun _ => hp⟩
  · have hij := Ne.symm hji
    have hm : masks i d e j = r (flipE (index (d j) (e j))) := by simp [masks, hji]
    rw [hm] at hs
    refine ⟨fun hy => False.elim (hji hy.1), fun _ => ?_⟩
    simp only [colouring, if_neg hji, shared, hs, fill_dropCoord d e j i hij,
      (flipped _).1, (flipped _).2.1]
    exact secondary _ _ _

/-- For each requested exception we obtain *one* assignment of all variables
    giving 012 there and only permitted permutations everywhere else. -/
theorem private_witness (hg : NoRectangle G) (L : List I) (hall : ∀ k, k ∈ L)
    (i : I) (d : I → Edge G) :
    ∃ (U : (j : I) → Context G j → A → Colour)
      (V : (j : I) → Context G j → B → Colour)
      (C : (I → Edge G) → Colour),
      ∀ (j : I) (e : I → Edge G), Correct (j = i ∧ e = d)
        (U j (dropCoord j e) (e j).val.1)
        (V j (dropCoord j e) (e j).val.2)
        (C e) := by
  refine ⟨fun j q a => colouring L i d j q (foldA (d j) a),
          fun j q b => colouring L i d j q (foldB (d j) b),
          shared L i d, ?_⟩
  intro j e
  obtain ⟨h₁, h₂⟩ := fold_spec hg (d j) (e j)
  simp only [h₁, h₂]
  exact sliced L hall i d j e

#print axioms fold_spec
#print axioms total_peel
#print axioms sliced
#print axioms private_witness

end BCK.Slices
