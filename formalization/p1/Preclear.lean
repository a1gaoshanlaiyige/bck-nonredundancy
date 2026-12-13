import OrderedJoins

/-!
# A common budget for diagonal entries and exceptional tests

For a centered bit a ∈ {−1,2}, a² = a+2. Thus the diagonal of the
matrix of products, together with a constant coordinate, already
records every equation on a triple. Eliminating those n+1 coordinates
discards *all* the linearly exceptional tests. Symmetry and all
available column equations are retained at each surviving index.
-/

namespace Erasure

open P1 (Eight evaluate)
open P1.Trace P1.Dynamic

variable {n t : Nat}

def prefixSpace (C : Fin t → Eight (Fin n)) (i : Fin t) (f : Fin n → Rat) :=
  ∀ j, j ≤ i → Lines (C j) f

theorem prefix_closed (C : Fin t → Eight (Fin n)) (i : Fin t) : Closed (prefixSpace C i) :=
  ⟨fun _ _ => (lines_closed _).1,
    fun _ _ _ hf hg j hj => (lines_closed _).2 _ _ _ (hf j hj) (hg j hj)⟩

structure Prepared (C : Fin t → Eight (Fin n)) (s : List (Fin t)) : Prop where
  nd : s.Nodup
  rows : ∀ i ∈ s, ∃ f, prefixSpace C i f ∧ ∀ x, f x ≠ 0
  hit : ∀ i ∈ s, ∃ M,
    Channel (prefixSpace C i) M ∧ M (ends (C i)) ≠ 0 ∧
    ∀ j ∈ s, j < i → M (ends (C j)) = 0

namespace Preclear

abbrev Slot (n : Nat) := Option (Fin n × Fin n)
abbrev Aug (n : Nat) := Slot n → Rat

def matrix (F : Aug n) (ab : Fin n × Fin n) := F (some ab)
def linear (F : Aug n) (x : Fin n) := F (some (x,x)) - 2 * F none

def feature (σ : Fin n → Bool) : Aug n
  | none => 1
  | some p => squareRow (lift σ) p

theorem read (σ : Fin n → Bool) : linear (feature σ) = lift σ := by
  funext x
  cases e : σ x <;> simp [linear,feature,squareRow,lift,code,e] <;> grind

variable {C : Fin t → Eight (Fin n)} {σ : Fin t → Fin n → Bool}

def affine (c : Eight (Fin n)) (F : Aug n) := Lines c (linear F)

def shape (C : Fin t → Eight (Fin n)) (i : Fin t) (F : Aug n) :=
  (∀ a b, matrix F (a,b) = matrix F (b,a)) ∧
  ∀ a, prefixSpace C i (fun x => matrix F (x,a))

def earlier (C : Fin t → Eight (Fin n)) (i : Fin t) (F : Aug n) :=
  affine (C i) F ∧ shape C i F ∧ Test (C i) (matrix F)

def current (C : Fin t → Eight (Fin n)) (σ : Fin t → Fin n → Bool)
    (i : Fin t) (F : Aug n) :=
  ¬affine (C i) F ∨
  (Lines (C i) (lift (σ i)) ∧ shape C i F ∧ ¬Test (C i) (matrix F))

theorem affine_closed (c : Eight (Fin n)) : Closed (affine c) := by
  have h := lines_closed c
  constructor
  · have h₀ : linear (fun _ => 0 : Aug n) = fun _ => 0 := by
      funext x
      unfold linear
      grind
    unfold affine
    rw [h₀]
    exact h.1
  intro f g k hf hg
  have he : linear (axpy f g k) = axpy (linear f) (linear g) k := by
    funext x
    unfold linear axpy
    grind
  unfold affine
  rw [he]
  exact h.2 _ _ _ hf hg

theorem shape_closed (C : Fin t → Eight (Fin n)) (i : Fin t) : Closed (shape C i) := by
  have h := prefix_closed C i
  constructor
  · exact ⟨fun _ _ => rfl,fun _ => h.1⟩
  intro f g k hf hg
  refine ⟨?_,fun a => h.2 _ _ k (hf.2 a) (hg.2 a)⟩
  intro a b
  change matrix f (a,b) + k * matrix g (a,b) = matrix f (b,a) + k * matrix g (b,a)
  rw [hf.1,hg.1]

theorem earlier_closed (C : Fin t → Eight (Fin n)) (i : Fin t) : Closed (earlier C i) :=
  ⟨⟨(affine_closed _).1,(shape_closed _ _).1,(test_closed _).1⟩,
    fun f g k hf hg => ⟨(affine_closed _).2 f g k hf.1 hg.1,
      (shape_closed _ _).2 f g k hf.2.1 hg.2.1,
      (test_closed _).2 _ _ k hf.2.2 hg.2.2⟩⟩

theorem add (C : Fin t → Eight (Fin n)) (σ : Fin t → Fin n → Bool)
    (i : Fin t) (f g : Aug n) (k : Rat) (hf : current C σ i f) (hg : earlier C i g) :
    current C σ i (axpy f g k) := by
  rcases hf with hf | ⟨hl,hs,ht⟩
  · exact Or.inl (fails_add (affine_closed _) _ _ _ hf hg.1)
  exact Or.inr ⟨hl,(shape_closed _ _).2 _ _ _ hs hg.2.1,
    fails_add (test_closed _) _ _ _ ht hg.2.2⟩

theorem as_shape {i : Fin t} {σ : Fin n → Bool}
    (hf : prefixSpace C i (lift σ)) : shape C i (feature σ) := by
  refine ⟨fun a b => Rat.mul_comm _ _,?_⟩
  intro a
  have h := prefix_closed C i
  have e : (fun x => matrix (feature σ) (x,a)) =
      axpy (fun _ => 0) (lift σ) (lift σ a) := by
    funext x
    simp only [matrix,feature,squareRow,axpy,Rat.zero_add,Rat.mul_comm]
  rw [e]
  exact h.2 _ _ _ h.1 hf

theorem triangular (h : ∀ i, ¬P1.Q (evaluate (σ i) (C i)))
    (k : ∀ i j, j < i → P1.Q (evaluate (σ i) (C j))) :
    Tri (earlier C) (current C σ) (List.finRange t) (fun i => feature (σ i)) := by
  intro i _
  have hprev (j) (hj : j < i) := (test_iff _ _).mp (k i j hj)
  constructor
  · by_cases e : Lines (C i) (lift (σ i))
    · refine Or.inr ⟨e,as_shape ?_,fun ht => h i ((test_iff _ _).mpr ⟨e,ht⟩)⟩
      intro j hj
      by_cases h' : i = j
      · subst j; exact e
      exact (hprev _ (by omega)).1
    left
    unfold affine
    rw [read]
    exact e
  intro j _ hj
  refine ⟨?_,as_shape (fun k hk => (hprev k (by omega)).1),(hprev j hj).2⟩
  unfold affine
  rw [read]
  exact (hprev j hj).1

theorem prepare (h : ∀ i, ¬P1.Q (evaluate (σ i) (C i)))
    (k : ∀ i j, j < i → P1.Q (evaluate (σ i) (C j))) :
    ∃ s, t ≤ s.length + (n+1) ∧ Prepared C s := by
  let kill := none :: (List.finRange n).map (fun x => some (x,x))
  obtain ⟨s,F,hn,_,hl,htri,hz⟩ :=
    clear_tri (earlier C) (current C σ) (earlier_closed C) (add C σ)
      _ (P1.Ordered.indices t) _ (triangular h k) kill
  have hd (i) (hi : i ∈ s) (x : Fin n) : matrix (F i) (x,x) = 0 :=
    hz i hi _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩))
  have live (i) (hi : i ∈ s) :
      Lines (C i) (lift (σ i)) ∧ shape C i (F i) ∧ ¬Test (C i) (matrix (F i)) := by
    apply Or.resolve_left (htri i hi).1
    have e : linear (F i) = fun _ => 0 := by
      funext x
      change matrix (F i) (x,x) - 2 * (F i) none = 0
      rw [hd i hi x,hz _ hi none (by simp [kill])]
      grind
    intro hbad
    apply hbad
    rw [affine,e]
    exact (lines_closed _).1
  refine ⟨s,by simpa [kill] using hl,hn,?_,?_⟩
  · intro i hi
    refine ⟨lift (σ i),?_,?_⟩
    · intro j hj
      by_cases he : j = i
      · subst j; exact (live i hi).1
      exact ((test_iff _ _).mp (k i j (by omega))).1
    intro x
    cases e : σ i x <;> simp [lift,code,e] <;> grind
  intro i hi
  obtain ⟨_,⟨hm,hc⟩,hb⟩ := live i hi
  have hM : Channel (prefixSpace C i) (matrix (F i)) := ⟨hm,hd i hi,hc⟩
  exact ⟨_,hM,fun he => hb ((entry_test hM _).mpr he),
    fun j hj hj' => (entry_test hM _).mp ((htri i hi).2 _ hj hj').2.2⟩

end Preclear
end Erasure

#print axioms Erasure.Preclear.prepare
