import CenteredSquares

/-!
# Counting genuine joins

The lists in a valid table partition Fin n: total length and coverage
already rule out repeated membership. When a cut that was constant on
each old block ceases to be so, at least one block has been lost.
Here we count only the off-diagonal determining pairs, without using
the ledger of saved pairs.
-/

namespace Erasure.Forest

open P1.Trace

variable {A : Type} {n : Nat}

private theorem size_sub {l r : List A} (h : l.Nodup) (k : l ⊆ r) :
    l.length ≤ r.length ∧ (r.length ≤ l.length → l.Perm r) := by
  classical
  induction l generalizing r with
  | nil => simp
  | cons x l ih =>
    obtain ⟨ha,hb⟩ := List.nodup_cons.mp h
    have hx : x ∈ r := k (by simp)
    obtain ⟨hu,hv⟩ := ih (r := r.erase x) hb (by
      intro y hy
      have hn : y ≠ x := fun e => ha (e ▸ hy)
      exact (List.mem_erase_of_ne hn).mpr (k (List.mem_cons_of_mem _ hy)))
    have hl := List.length_erase_of_mem hx
    have := List.length_pos_of_mem hx
    rw [List.length_cons]
    exact ⟨by omega,fun h => ((hv (by omega)).cons x).trans (List.perm_cons_erase hx).symm⟩

private theorem total (l : List (Block A)) :
    (l.flatMap Block.full).length = mass l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatMap_cons,List.length_append,ih,mass,Block.mass]

namespace Table

variable {u v : Table (Fin n)} {b c : Block (Fin n)} {x y z : Fin n}
         {W V : (Fin n → Rat) → Prop}

theorem Valid.separate (h : u.Valid n W) :
    u.blocks.Pairwise (fun b c => ∀ a ∈ b.full, ∀ d ∈ c.full, a ≠ d) := by
  have hs : List.finRange n ⊆ u.blocks.flatMap Block.full := by
    intro a _
    exact List.mem_flatMap.mpr (h.cover a)
  have he := (size_sub (P1.Ordered.indices n) hs).2 (by rw [total,h.size,List.length_finRange]; exact Nat.le_refl _)
  exact (List.pairwise_flatMap.mp (he.nodup_iff.mp (P1.Ordered.indices n))).2

theorem Valid.unique (h : u.Valid n W)
    (hb : b ∈ u.blocks) (hc : c ∈ u.blocks) (hx : x ∈ b.full) (hy : x ∈ c.full) :
    b = c := by
  let R := fun a d : Block (Fin n) => x ∈ a.full → x ∈ d.full → a = d
  have hp : u.blocks.Pairwise R := h.separate.imp fun h ha hd => False.elim (h _ ha _ hd rfl)
  have hq : u.blocks.Pairwise (flip R) := hp.imp fun h hd ha => (h ha hd).symm
  exact List.Pairwise.forall_of_forall_of_flip (fun _ _ _ _ => rfl) hp hq hb hc hx hy

theorem Valid.distinct (h : u.Valid n W) : u.blocks.Nodup := by
  apply List.Pairwise.imp_of_mem _ h.separate
  intro b c hb _ g e
  subst c
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (h.law _ hb).pos
  exact g _ hx _ hx rfl

def Flat (u : Table (Fin n)) (p : Fin n → Bool) :=
  ∀ b ∈ u.blocks, ∀ x ∈ b.full, ∀ y ∈ b.full, p x = p y

theorem Step.flat (e : u.Step v) {p : Fin n → Bool} (h : v.Flat p) : u.Flat p := by
  intro b hb x hx y hy
  obtain ⟨c,hc,he⟩ := e.grow _ hb
  exact h _ hc _ (he hx) _ (he hy)

theorem Valid.isolate (h : u.Valid n W) (hb : b ∈ u.blocks) :
    u.Flat (fun x => decide (x ∈ b.full)) := by
  intro c hc x hx y hy
  by_cases he : b = c
  · subst c; simp [hx,hy]
  have hnx : x ∉ b.full := fun hz => he (h.unique hb hc hz hx)
  have hny : y ∉ b.full := fun hz => he (h.unique hb hc hz hy)
  simp [hnx,hny]


/-- Losing an old cut uses up at least one block. -/
theorem Step.drop (e : u.Step v) (hu : u.Valid n W) (hv : v.Valid n V)
    {p : Fin n → Bool} (hp : u.Flat p) (hq : ¬v.Flat p) :
    v.blocks.length < u.blocks.length := by
  classical
  let f : Block (Fin n) → Block (Fin n) :=
    fun b => if hb : b ∈ u.blocks then Classical.choose (e.grow b hb) else b
  have good (b) (hb : b ∈ u.blocks) : f b ∈ v.blocks ∧ b.full ⊆ (f b).full := by
    simp only [f,dif_pos hb]
    exact Classical.choose_spec (e.grow b hb)
  have extend (d) (hd : d ∈ v.blocks) (x) (hx : x ∈ d.full) :
      ∃ b ∈ u.blocks, f b = d ∧ x ∈ b.full := by
    obtain ⟨b,hb,g⟩ := hu.cover x
    exact ⟨b,hb,hv.unique (good b hb).1 hd ((good b hb).2 g) hx,g⟩
  have coll : ∃ b ∈ u.blocks, ∃ c ∈ u.blocks, b ≠ c ∧ f b = f c := by
    apply Classical.byContradiction
    intro no
    apply hq
    intro d hd x hx y hy
    obtain ⟨b,hb,eb,hx'⟩ := extend _ hd _ hx
    obtain ⟨c,hc,ec,hy'⟩ := extend _ hd _ hy
    have eq : b = c := Classical.byContradiction fun ne =>
      no ⟨b,hb,c,hc,ne,eb.trans ec.symm⟩
    subst c
    exact hp b hb _ hx' _ hy'
  obtain ⟨b,hb,c,hc,hne,he⟩ := coll
  have hs : v.blocks ⊆ (u.blocks.erase b).map f := by
    intro d hd
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (hv.law _ hd).pos
    obtain ⟨a,ha,hfa,_⟩ := extend _ hd _ hx
    by_cases h : a = b
    · subst a
      exact List.mem_map.mpr ⟨c,(List.mem_erase_of_ne (Ne.symm hne)).mpr hc,
        he.symm.trans hfa⟩
    exact List.mem_map.mpr ⟨a,(List.mem_erase_of_ne h).mpr ha,hfa⟩
  have hl := (size_sub hv.distinct hs).1
  rw [List.length_map,List.length_erase_of_mem hb] at hl
  have := List.length_pos_of_mem hb
  omega

private def strictPairs : List A → List (A × A)
  | [] => []
  | x::l => (l.map fun y => (x,y)) ++ strictPairs l

private theorem strictPairs_length (r : List A) :
    2*(strictPairs r).length + r.length = r.length^2 := by
  induction r with
  | nil => rfl
  | cons x l ih =>
    rw [strictPairs,List.length_append,List.length_map,List.length_cons]
    grind

private theorem strictPairs_mem {x y : A} {l : List A}
    (hx : x ∈ l) (hy : y ∈ l) (hn : x ≠ y) :
    (x,y) ∈ strictPairs l ∨ (y,x) ∈ strictPairs l := by
  induction l with
  | nil => simp at hx
  | cons a r ih =>
    rw [strictPairs]
    rcases List.mem_cons.mp hx with ha | hr
    · subst x
      have h := (List.mem_cons.mp hy).resolve_left (Ne.symm hn)
      exact Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,h,rfl⟩)))
    rcases List.mem_cons.mp hy with ha | hs
    · subst y
      exact Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,hr,rfl⟩)))
    exact (ih hr hs).imp (fun h => List.mem_append.mpr (Or.inr h))
      (fun h => List.mem_append.mpr (Or.inr h))

private theorem off_bound (l : List (Block (Fin n))) (h : ∀ b ∈ l, b.Good W) :
    8*(l.flatMap fun b => strictPairs b.free).length ≤ (mass l)^2 := by
  induction l with
  | nil => simp [mass]
  | cons b l ih =>
    have h₀ := h b (by simp)
    have ht := ih (fun _ hb => h _ (List.mem_cons_of_mem _ hb))
    have h₁ : 8*(strictPairs b.free).length ≤ b.mass^2 := by
      have he := h₀.cap
      have hh := strictPairs_length b.free
      by_cases hz : b.free.length = 0
      · rw [hz] at hh; omega
      have hp := Nat.pow_le_pow_left (show 2*b.free.length-1 ≤ b.mass by omega) 2
      have hsq : (2*b.free.length-1)^2 + 4*b.free.length = 4*b.free.length^2 + 1 := by
        have ha : 2*b.free.length = (2*b.free.length-1)+1 := by omega
        grind
      omega
    rw [List.flatMap_cons,List.length_append,mass,Nat.mul_add]
    have hx : b.mass^2 + mass l ^ 2 ≤ (b.mass + mass l)^2 := by
      simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]
      omega
    omega

def off (u : Table A) := u.blocks.flatMap (fun b => strictPairs b.free)

theorem off_count (h : u.Valid n W) : 8*u.off.length ≤ n^2 := by
  have hh := off_bound _ h.law
  rw [h.size] at hh
  exact hh

theorem off_mem (hb : b ∈ u.blocks) (hx : x ∈ b.free) (hy : y ∈ b.free) (hn : x ≠ y) :
    (x,y) ∈ u.off ∨ (y,x) ∈ u.off :=
  (strictPairs_mem hx hy hn).imp (fun h => List.mem_flatMap.mpr ⟨b,hb,h⟩)
    (fun h => List.mem_flatMap.mpr ⟨b,hb,h⟩)

end Table
end Erasure.Forest

#print axioms Erasure.Forest.Table.Step.drop
#print axioms Erasure.Forest.Table.off_count
