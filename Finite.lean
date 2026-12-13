import Affine

/-!
# Finite non-redundancy witnesses with exact counts

This file does not depend on a library for cardinal arithmetic. A Code V n is a
bijection of V with Fin n, with both inverse laws checked. The cost of the
endpoint variables is paid **per slice**, never per clause.
-/

namespace BCK.Finite
open BCK.Cycles BCK.Slices BCK.Encoding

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

def vectors (c : Code U m) (hm : 0 < m) : (k : Nat) → Code (Fin k → U) (m^k)
  | 0 => {
      enc := fun _ => ⟨0, by simp⟩
      dec := fun _ => Fin.elim0
      dec_enc := by intro f; funext i; exact Fin.elim0 i
      enc_dec := by intro i; apply Fin.ext; change 0 = i.val; have h : i.val < 1 := Nat.lt_of_lt_of_eq i.isLt (Nat.pow_zero m); omega
    }
  | k+1 =>
    (((vectors c hm k).prod c (Nat.pow_pos hm)).byIso
      (fun f : Fin (k+1) → U => ((fun i : Fin k => f i.succ), f 0))
      (fun p => Fin.cases p.2 p.1)
      (by intro f; funext i; induction i using Fin.cases <;> simp)
      (by intro p; simp)).resize (Nat.pow_succ m k).symm

/-- Delete one coordinate of Fin (k+1), with an explicit inverse reindexing. -/
def up {k : Nat} (j : Fin (k+1)) (i : Fin k) : {a // a ≠ j} :=
  ⟨⟨if i.val < j.val then i.val else i.val+1, by split <;> omega⟩, by
    intro h
    have := congrArg Fin.val h
    simp only at this
    split at this <;> omega⟩

def down {k : Nat} (j : Fin (k+1)) (i : {a // a ≠ j}) : Fin k :=
  ⟨if i.val.val < j.val then i.val.val else i.val.val-1, by
    have := i.property
    split <;> omega⟩

theorem up_down {k : Nat} (j : Fin (k+1)) (i : {a // a ≠ j}) :
    up j (down j i) = i := by
  apply Subtype.ext
  apply Fin.ext
  have := i.property
  simp only [up, down]
  split <;> first | omega | split <;> omega

theorem down_up {k : Nat} (j : Fin (k+1)) (i : Fin k) :
    down j (up j i) = i := by
  apply Fin.ext
  simp only [up, down]
  split <;> first | omega | split <;> omega

end Code


/-- An actual indexed BCK instance on Fin n, with the stronger requirement
    that every exceptional output is 012 and that the list is satisfiable. -/
def HasBCK (n t : Nat) : Prop :=
  ∃ f : Fin t → Colour → Fin n,
    (∃ σ : Fin n → Colour, ∀ c,
      Good (σ (f c 0)) (σ (f c 1)) (σ (f c 2))) ∧
    (∀ i, ∃ σ : Fin n → Colour, ∀ c, Correct (c = i)
      (σ (f c 0)) (σ (f c 1)) (σ (f c 2)))

/-- No extra clauses are charged for the one-hot assignments. -/
def HasBoolBCK (n t : Nat) : Prop :=
  ∃ f : Fin t → Colour → Colour → Fin n,
    (∃ σ : Fin n → Bool, ∀ c, BoolBCK (fun i j => σ (f c i j))) ∧
    (∀ i, ∃ σ : Fin n → Bool, ∀ c,
      let M : Matrix := fun u v => σ (f c u v)
      (c = i → IdMatrix M) ∧ (c ≠ i → BoolBCK M))

theorem toBool {n t : Nat} (h : HasBCK n t) : HasBoolBCK (3*n) t := by
  rcases h with ⟨f, ⟨τ, ht⟩, hw⟩
  let b := (Code.fin 3).prod (Code.fin n) (by decide)
  refine ⟨fun c i j => b.enc (j, f c i), ?_, ?_⟩
  · refine ⟨fun l => decide ((b.dec l).1 = τ (b.dec l).2), ?_⟩
    intro c
    simp only [b.dec_enc]
    exact (bits (fun i => τ (f c i))).1.mp (ht c)
  · intro i
    obtain ⟨σ, hs⟩ := hw i
    obtain ⟨ρ, hr⟩ := lift_bits f i σ hs
    refine ⟨fun l => ρ ((b.dec l).2, (b.dec l).1), ?_⟩
    intro c
    simp only [b.dec_enc]
    exact hr c

theorem forbidden : ∀ x y z : Colour, Target x y z → ¬Good x y z := by decide

theorem id_forbidden (M : Matrix) (e : IdMatrix M) : ¬BoolBCK M :=
  fun p => p.2 e

variable {A B : Type} {G : A → B → Bool}

abbrev Index (G : A → B → Bool) (k : Nat) :=
  Fin (k+1) × (Fin (k+1) → Edge G)

abbrev Vertex (G : A → B → Bool) (k : Nat) :=
  (Fin (k+1) → Edge G) ⊕ ((Fin (k+1) × (Fin k → Edge G)) × (A ⊕ B))

def sliceKey {k : Nat} (j : Fin (k+1)) (e : Fin (k+1) → Edge G) : Fin k → Edge G :=
  fun z => e (Code.up j z).val

def contextOf {k : Nat} (j : Fin (k+1)) (x : Fin k → Edge G) : Context G j :=
  fun z => x (Code.down j z)

theorem context_key {k : Nat} (j : Fin (k+1)) (e : Fin (k+1) → Edge G) :
    contextOf j (sliceKey j e) = dropCoord j e := by
  funext z
  simp [contextOf, sliceKey, Code.up_down, dropCoord]

def names {k : Nat} (c : Index G k) (r : Colour) : Vertex G k :=
  if r = 0 then .inr ((c.1, sliceKey c.1 c.2), .inl (c.2 c.1).val.1)
  else if r = 1 then .inr ((c.1, sliceKey c.1 c.2), .inr (c.2 c.1).val.2)
  else .inl c.2

def award {k : Nat} (U : (j : Fin (k+1)) → Context G j → A → Colour)
    (V : (j : Fin (k+1)) → Context G j → B → Colour)
    (C : (Fin (k+1) → Edge G) → Colour) : Vertex G k → Colour
  | .inl e => C e
  | .inr ((j, x), .inl a) => U j (contextOf j x) a
  | .inr ((j, x), .inr b) => V j (contextOf j x) b

theorem raw_private [DecidableEq A] [DecidableEq B] (hg : NoRectangle G)
    {k : Nat} (p : Index G k) :
    ∃ σ : Vertex G k → Colour, ∀ c : Index G k, Correct (c = p)
      (σ (names c 0)) (σ (names c 1)) (σ (names c 2)) := by
  obtain ⟨U,V,C,h⟩ := private_witness hg (List.finRange (k+1)) List.mem_finRange p.1 p.2
  refine ⟨award U V C, ?_⟩
  rintro ⟨j, e⟩
  change Correct ((j,e) = p)
    (U j (contextOf j (sliceKey j e)) (e j).val.1)
    (V j (contextOf j (sliceKey j e)) (e j).val.2)
    (C e)
  rw [context_key, Prod.ext_iff]
  exact h j e

def trivial {k : Nat} : Vertex G k → Colour
  | .inl _ => 1
  | .inr (_, .inl _) => 0
  | .inr (_, .inr _) => 2

theorem numbered [DecidableEq A] [DecidableEq B] (hg : NoRectangle G)
    {k n t : Nat} (v : Code (Vertex G k) n) (u : Code (Index G k) t) :
    HasBCK n t := by
  refine ⟨fun c r => v.enc (names (u.dec c) r), ?_, ?_⟩
  · refine ⟨fun i => trivial (v.dec i), ?_⟩
    intro c
    simp only [v.dec_enc]
    change Good 0 2 1
    decide
  · intro i
    obtain ⟨σ, hs⟩ := raw_private hg (u.dec i)
    refine ⟨fun j => σ (v.dec j), ?_⟩
    intro c
    have h : u.dec c = u.dec i ↔ c = i := by
      constructor
      · intro eq
        simpa only [u.enc_dec] using congrArg u.enc eq
      · exact congrArg u.dec
    simp only [v.dec_enc]
    have aux := hs (u.dec c)
    rw [h] at aux
    exact aux

theorem with_counts [DecidableEq A] [DecidableEq B] (hg : NoRectangle G)
    {a b m : Nat} (p : Code A a) (l : Code B b) (r : Code (Edge G) m)
    (hm : 0 < m) (k : Nat) :
    HasBCK (m^(k+1) + ((k+1) * m^k) * (a+b)) ((k+1) * m^(k+1)) := by
  have hk : 0 < k+1 := Nat.zero_lt_succ k
  exact numbered hg
    ((r.vectors hm (k+1)).sum
      (((Code.fin (k+1)).prod (r.vectors hm k) hk).prod (p.sum l)
        (Nat.mul_pos hk (Nat.pow_pos hm))))
    ((Code.fin (k+1)).prod (r.vectors hm (k+1)) hk)

#print axioms forbidden
#print axioms id_forbidden
#print axioms toBool
#print axioms with_counts

end BCK.Finite
