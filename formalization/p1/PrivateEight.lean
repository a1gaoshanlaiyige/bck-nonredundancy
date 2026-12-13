import PrivateSaturate

/-!
# The ordinary private maximum on seven and eight variables

In a saturated board, four states form a parallelogram, so no linear
row can separate a corner. At one chosen corner the only candidate
private pair has no simultaneous blocker among the seven columns, or
is repeated. The two pairs of an affine square cannot both use it.

Together with the certified six-column theorem and the linear lower
bound this treats every prescribed sequence of erasures on n ≤ 8.
-/

namespace Erasure.Star
open Latin P1.Spread
variable {n t : Nat} {m : Fin t → Mode} {T : Table n t m}
    {U V L : List (Fin n)} {i j h k : Fin t} {x y a b z d e : Fin n}

open Board
namespace Thorn
variable {F : Twin T U i} (R : Thorn F) {s : List (Fin t)}

theorem low_bits (c : Trimmed T U R.cols s) {y d : Bool}
    (h : R.code j = (false,false,y,d)) :
    T.w j F.z = false ∧ T.w j F.x = false ∧ T.w j F.a = true ∧
    T.w j F.y = y ∧ T.w j F.b = !y ∧ T.w j R.d = d ∧ T.w j R.e = !d := by
  simp only [code,Prod.mk.injEq] at h
  have l := F.l j
  have r := F.r j
  have p := R.l j
  have v : T.w j R.v = false := by
    rcases R.side_forced c with f|f <;> simp [f,h.1,h.2.1]
  rw [h.1,h.2.1] at l
  rw [h.1,h.2.2.1] at r
  rw [v,h.2.2.2] at p
  have comb {u v : Bool} (q : one false u v) : v = !u := by
    cases u <;> cases v <;> simp [one] at q ⊢
  exact ⟨h.1,h.2.1,comb l,h.2.2.1,comb r,h.2.2.2,comb p⟩

theorem high_bits {d : Bool}
    (h : R.code j = (false,true,false,d)) :
    T.w j F.x = true ∧ T.w j F.b = true ∧ T.w j R.d = d := by
  simp only [code,Prod.mk.injEq] at h
  have r := F.r j
  rw [h.1,h.2.2.1] at r
  exact ⟨h.2.1,by cases e : T.w j F.b <;> simp [e,one] at r ⊢,h.2.2.2⟩

theorem square (u : Reps T U) (c : Trimmed T U R.cols s)
    (hj : j ∈ s) (a : R.code j = (false,false,false,true)) :
    Nonempty (Grid T U j) := by
  obtain ⟨k,hk,b⟩ := R.four c true false
  obtain ⟨h,hh,d⟩ := R.four c false false
  obtain ⟨g,hg,e⟩ := R.four c true true
  have neq {r : Fin t} (h : R.code r ≠ (false,false,false,true)) : r ≠ j :=
    fun eq => h (eq.symm ▸ a)
  refine c.quadrangle hj hk hh hg (neq (by rw [b]; decide))
    (neq (by rw [d]; decide)) (neq (by rw [e]; decide)) ?_ u
  have x := R.low_bits c a
  have y := R.low_bits c b
  have z := R.low_bits c d
  have w := R.low_bits c e
  intro v hv
  simp [cols,Twin.nodes] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Parallel,x,y,z,w]

theorem lonely (c : Trimmed T U R.cols s)
    (a : R.code j = (false,false,false,true)) (hx : x ∈ R.cols) (hy : y ∈ R.cols)
    (p : Spot T j x y) :
    (x = F.b ∧ y = R.d) ∨ (x = R.d ∧ y = F.b) := by
  obtain ⟨k,_,b⟩ := R.four c false false
  obtain ⟨h,_,d⟩ := R.four c true true
  have nk : k ≠ j := fun eq => by rw [eq,a] at b; contradiction
  have nh : h ≠ j := fun eq => by rw [eq,a] at d; contradiction
  have aa := R.low_bits c a
  have ab := R.low_bits c b
  have ad := R.low_bits c d
  have hit := (p j).mpr rfl
  have no := mt (p k).mp nk
  have no' := mt (p h).mp nh
  simp [cols,Twin.nodes] at hx hy
  simp only [Bool.not_true,Bool.not_false] at aa ab ad
  grind (splits := 24)

theorem shield (c : Trimmed T U R.cols s) (g : Grid T U j)
    (a : R.code j = (false,false,false,true)) :
    Spot T j F.b R.d ∧
    ∃ v ∈ R.cols, ∀ k, T.w k F.b = true ∨ T.w k R.d = true → T.w k v = false := by
  obtain ⟨p,q,r⟩ := c.safe _ g.memX _ g.memA _ g.memR g.top
  obtain ⟨p',q',r'⟩ := c.safe _ g.memB _ g.memY _ g.memU g.bottom
  have l := (c.safe _ g.memX _ g.memB _ g.memW g.left).2.2
  have l' := (c.safe _ g.memA _ g.memY _ g.memV g.right).2.2
  have pm := R.lonely c a r r' g.spot
  have pl := R.lonely c a l l' g.otherSpot
  constructor
  · have s := g.spot
    rcases pm with ⟨f,h⟩|⟨f,h⟩ <;> rw [f,h] at s
    · exact s
    exact s.flip
  rcases pm with ⟨f,h⟩|⟨f,h⟩ <;> rcases pl with ⟨a',b'⟩|⟨a',b'⟩
  · exact ⟨_,q,fun k t => t.elim (by rw [←f]; exact g.top.rotate.blocked)
      (by rw [←b']; exact g.right.flip.blocked)⟩
  · exact ⟨_,p,fun k t => t.elim (by rw [←f]; exact g.top.flip.blocked)
      (by rw [←a']; exact g.left.flip.blocked)⟩
  · exact ⟨_,q',fun k t => t.elim (by rw [←h]; exact g.bottom.rotate.blocked)
      (by rw [←b']; exact g.right.rotate.blocked)⟩
  exact ⟨_,p',fun k t => t.elim (by rw [←h]; exact g.bottom.flip.blocked)
    (by rw [←a']; exact g.left.rotate.blocked)⟩

theorem impossible (u : Reps T U) (c : Trimmed T U R.cols s) : False := by
  obtain ⟨j,hj,a⟩ := R.four c false true
  obtain ⟨g⟩ := R.square u c hj a
  obtain ⟨spot,v,hv,shield⟩ := R.shield c g a
  rcases R.final c with ⟨_,k,_,b⟩|⟨_,k,_,b⟩
  · obtain ⟨_,q,r⟩ := R.high_bits b
    have e := (spot k).mp ⟨q,r⟩
    rw [e,a] at b
    contradiction
  obtain ⟨l,_,d⟩ := R.four c true true
  obtain ⟨o,_,e⟩ := R.four c false false
  obtain ⟨h,_,f⟩ := R.fourth c
  have s := R.low_bits c a
  have l₁ := R.low_bits c d
  have o₁ := R.low_bits c e
  obtain ⟨x',b',_⟩ := R.high_bits f
  simp only [code,Prod.mk.injEq] at b
  have sk := shield k (.inr b.2.2.2)
  have sj := shield j (.inr s.2.2.2.2.2.1)
  have sl := shield l (.inr l₁.2.2.2.2.2.1)
  have so := shield o (.inl o₁.2.2.2.2.1)
  have sh := shield h (.inl b')
  simp only [Bool.not_false,Bool.not_true] at s l₁ o₁
  simp [cols,Twin.nodes] at hv
  grind (splits := 16)

end Thorn

theorem Table.upper_eight (T : Table n t m) (hn : n ≤ 8) : t ≤ n := by
  by_cases h : n ≤ 6
  · exact T.upper_six h
  apply Nat.le_of_not_gt
  intro many
  have ht : 8 ≤ t := by omega
  obtain ⟨U,u⟩ := T.reps
  obtain ⟨i,g,free⟩ := u.unpinned many
  obtain ⟨F⟩ := u.fan8 hn ht free g
  obtain ⟨G,hG⟩ := F.branch (F.exposed u hn ht many)
  obtain ⟨R⟩ := hG
  obtain ⟨_,c⟩ := R.reduced u hn ht many
  exact R.impossible u c

theorem exact_eight (m : Fin t → Mode) (hn : n ≤ 8) : Private n t m ↔ t ≤ n := by
  refine ⟨?_, linear_lower m⟩
  intro p
  obtain ⟨T⟩ := table_iff.mp p
  exact T.upper_eight hn

end Erasure.Star

#print axioms Erasure.Star.Table.upper_eight
#print axioms Erasure.Star.exact_eight
