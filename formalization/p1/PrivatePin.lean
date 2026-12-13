import StarForms

/-!
# The first genuinely nonlinear private product

If every witness can be isolated by a homogeneous functional of
the n coordinates, the list has length at most n. For an isolated
exact-one failure use centred bits if there are no true lines, and
the true line as a constant otherwise. Thus a larger list has two
distinct, nonconstant factors with private product.
-/

namespace Erasure.Star
open Latin P1.Trace P1.Dynamic
variable {n t : Nat} {m : Fin t → Mode} {T : Table n t m}
    {U : List (Fin n)} {i : Fin t} {x y a b z : Fin n}

def Pin (f : Fin t → Fin n → Rat) (i : Fin t) :=
  ∃ p, Hom p ∧ ∀ j, p (f j) = 0 ↔ j ≠ i

theorem pin_bound (f : Fin t → Fin n → Rat) (pin : ∀ i, Pin f i) : t ≤ n := by
  let p (i : Fin t) := Classical.choose (pin i)
  have law (i) : Hom (p i) ∧ ∀ j, p i (f j) = 0 ↔ j ≠ i := Classical.choose_spec (pin i)
  let pass (i g) := p i g = 0
  let hit (i g) := p i g ≠ 0
  have cut (i : Fin t) : Closed (pass i) := by
    refine ⟨(law i).1.zero,?_⟩
    intro v w k hv hw
    unfold pass at *
    rw [(law i).1,hv,hw,Rat.mul_zero,Rat.add_zero]
  have add (i v w k) (hv : hit i v) (hw : pass i w) : hit i (axpy v w k) := by
    unfold hit
    rw [(law i).1,hw,Rat.mul_zero,Rat.add_zero]
    exact hv
  have tri : Tri pass hit (List.finRange t) f := fun i _ =>
    ⟨fun h => ((law i).2 i).mp h rfl,fun j _ h => ((law j).2 i).mpr (by omega)⟩
  obtain ⟨r,F,_,_,len,resp,zero⟩ :=
    clear_tri pass hit cut add _ (P1.Ordered.indices t) f tri (List.finRange n)
  have empty : r = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    have eq : F i = fun _ => 0 := funext fun x => zero i hi _ (List.mem_finRange x)
    apply (resp i hi).1
    rw [eq]
    exact (law i).1.zero
  simp [empty] at len
  exact len

theorem LinearHit.centre (h : LinearHit T i x a b) :
    Pin (fun j v => 3 * row T j v - 1) i := by
  refine ⟨_,total_hom x a b,?_⟩
  intro j
  rw [←h j,←total_one]
  unfold total
  grind

theorem LinearHit.pin (h : LinearHit T i x a b) {u v w} (line : Triple T u v w) :
    Pin (row T) i := by
  refine ⟨fun f => total x a b f - total u v w f,?_,?_⟩
  · intro f g c
    dsimp only
    rw [total_hom,total_hom]; grind
  intro j
  dsimp only
  rw [←h j,←total_one,(total_one u v w T j).mpr (line _)]
  grind

theorem Reps.unpinned (u : Reps T U) (many : n < t) :
    ∃ i, ∃ _g : Grid T U i, ¬ Pin (Star.row T) i := by
  by_cases law : ∃ x a b, Triple T x a b
  · obtain ⟨x,a,b,l⟩ := law
    apply Classical.byContradiction
    intro nope
    have pin (i) : Pin (Star.row T) i := by
      rcases u.row i with ⟨_,_,_,_,_,_,p⟩|g
      · exact p.pin l
      obtain ⟨g⟩ := g
      exact Classical.byContradiction fun h => nope ⟨_,g,h⟩
    exact Nat.not_le.mpr many (pin_bound _ pin)
  have pin (i) : Pin (fun j v => 3 * Star.row T j v - 1) i := by
    rcases u.row i with ⟨_,_,_,_,_,_,p⟩|g
    · exact p.centre
    obtain ⟨g⟩ := g
    exact False.elim (law ⟨_,_,_,g.top⟩)
  exact False.elim (Nat.not_le.mpr many (pin_bound _ pin))

theorem pin_bit (h : ∀ j, T.w j x = true ↔ j = i) : Pin (row T) i := by
  refine ⟨fun f => f x,fun _ _ _ => rfl,?_⟩
  intro j
  rw [Ne,←h j]
  cases eq : T.w j x <;> simp [row,bit,eq] <;> decide

theorem Spot.unpinned (p : Spot T i x y) (free : ¬Pin (row T) i) :
    x ≠ y ∧ ∃ j, T.w j x = false := by
  constructor
  · intro eq
    subst y
    apply free
    exact pin_bit (x := x) (fun j => by simpa using p j)
  apply Classical.byContradiction
  intro nope
  apply free
  refine pin_bit (x := y) ?_
  intro j
  have h : T.w j x = true := by cases z : T.w j x; exact False.elim (nope ⟨j,z⟩); rfl
  simpa [h] using p j

end Erasure.Star

#print axioms Erasure.Star.Reps.unpinned
