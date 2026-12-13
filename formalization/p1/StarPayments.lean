import StarActive

/-!
# Paying for all failures of a full star at once

If a private product uses two leaves it is already charged to the
star. Otherwise it has an outside endpoint. Both endpoints can be
taken active: an outside top or bottom entry activates the corners
on its line, then both entries of the transposed private product.
-/

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

variable {X F W B R : List (Fin n)} {i : Fin t} {q : Nat}

theorem Spot.through (P : Pool T G E) (I : Indexing T G E z d)
    (hz : z ∈ G) (p : Spot T i a b)
    (ha : a ∈ z::I.leaves) (hb : b ∈ z::I.leaves)
    (hs : Sparse T s) (hi : i ∈ s) : Through T G z i := by
  have atI := (p i).mpr rfl
  rcases List.mem_cons.mp ha with rfl|u
  · rcases List.mem_cons.mp hb with h|v
    · exact False.elim (p.ne hs hi h.symm)
    have f := ((I.adj P).mp v).off P atI.1
    exact False.elim (Bool.false_ne_true (f.symm.trans atI.2))
  have f := (I.adj P).mp u
  rcases List.mem_cons.mp hb with rfl|v
  · exact False.elim (Bool.false_ne_true ((f.off P atI.2).symm.trans atI.1))
  have g := (I.adj P).mp v
  obtain ⟨u,hu,l⟩ := f.line P
  obtain ⟨v,hv,r⟩ := g.line P
  have hx := f.mem P
  have hy := g.mem P
  have q := p
  have h := hs
  obtain ⟨zx,za,xa⟩ := q.simple h hi l
  obtain ⟨zy,zb,yb⟩ := q.flip.simple h hi r
  have A : ArmAt T G (tri z a u) z a u := ⟨hz,hx,hu,zx,za,xa,l,fun _ => Iff.rfl⟩
  have B : ArmAt T G (tri z b v) z b v := ⟨hz,hy,hv,zy,zb,yb,r,fun _ => Iff.rfl⟩
  refine ⟨_,_,A.hits,B.hits,?_,A.here,B.here,_,A.rotate.here,
    Ne.symm zx,_,B.rotate.here,Ne.symm zy,q⟩
  intro eq
  obtain ⟨_,p⟩ := A.hits.through A.rotate.here (eq.symm ▸ B.rotate.here) (q.ne h hi)
  have on := (q i).mpr rfl
  have off := p.line.blocked on.2
  rw [on.1] at off
  contradiction

theorem Spot.arm (p : Spot T i x y) (hs : Sparse T s) (hi : i ∈ s)
    (ha : a ∈ G) (hx : x ∈ G) (hb : b ∈ G) (line : Triple T a x b) :
    ArmAt T G (tri a x b) a x b := by
  obtain ⟨l,h,r⟩ := p.simple hs hi line
  exact ⟨ha,hx,hb,l,h,r,line,fun _ => Iff.rfl⟩

theorem Active.all (P : Pool T G E) (R : Active T G E z V D)
    (done : Ready E z V) (A : ArmAt T G e a x b) (ha : a ∈ V) (ne : a ≠ z) :
    x ∈ V := by
  have mem := (P.mem e).mpr A.hits
  by_cases seen : e z
  · exact R.shut e (in_arms.mpr ⟨mem,seen⟩) a A.here ha ne x A.rotate.here
  exact done e mem seen x A.rotate.here

theorem Active.rim (P : Pool T G E) (I : Indexing T G E z d)
    (done : Ready E z V) (A : ArmAt T G e a x b) (out : x ∉ z::I.leaves) :
    a ∈ V ∧ a ≠ z ∧ b ∈ V ∧ b ≠ z := by
  have mem := (P.mem e).mpr A.hits
  have miss : ¬ e z := fun h =>
    out (List.mem_cons_of_mem _ ((I.adj P).mpr ⟨fun t =>
      out (List.mem_cons.mpr (.inl t)),_,mem,h,A.rotate.here⟩))
  have small := done e mem miss
  exact ⟨small a A.here,fun f => miss (f ▸ A.here),small b A.rotate.rotate.here,
    fun f => miss (f ▸ A.rotate.rotate.here)⟩

theorem Active.payment (J : Giant T U G k) (P : Pool T G E) (I : Indexing T G E z d)
    (R : Active T G E z V D) (done : Ready E z V)
    (hs : Sparse T s) (hi : i ∈ s) (miss : ¬Through T G z i) :
    ∃ x ∈ without U (z::I.leaves), ∃ y ∈ V ++ without U G, Spot T i x y := by
  obtain ⟨g⟩ := hs.grid J.reps hi
  by_cases hr : g.r ∈ G
  case neg =>
    have sub := (I.expose P (R.ex.sub R.root)).sub
    have off : g.u ∉ G := fun h => hr ((Form.link g _ J.shut).mpr h)
    exact ⟨_,omitted.mpr ⟨g.memR,fun h => hr (sub h)⟩,_,
      List.mem_append.mpr (.inr (omitted.mpr ⟨g.memU,off⟩)),g.spot⟩
  obtain ⟨x,a,r,b,y,u,w,v⟩ := g.inside J.shut hr
  have wv : g.w ∈ V ∧ g.v ∈ V := by
    by_cases p : g.r ∈ z::I.leaves
    · have off : g.u ∉ z::I.leaves := fun h =>
        miss (g.spot.through P I (R.ex.sub R.root) p h hs hi)
      obtain ⟨hb,db,hy,dy⟩ := Active.rim P I done
        (g.spot.flip.arm hs hi b u y g.bottom.flip) off
      exact ⟨R.all P done (g.otherSpot.arm hs hi b w x g.left.rotate) hb db,
        R.all P done (g.otherSpot.flip.arm hs hi y v a g.right.rotate) hy dy⟩
    obtain ⟨hx,dx,ha,da⟩ := Active.rim P I done
      (g.spot.arm hs hi x r a g.top.flip) p
    exact ⟨R.all P done (g.otherSpot.arm hs hi x w b g.left.flip) hx dx,
      R.all P done (g.otherSpot.flip.arm hs hi a v y g.right.flip) ha da⟩
  by_cases p : g.w ∈ z::I.leaves
  · have off : g.v ∉ z::I.leaves := fun h =>
      miss (g.otherSpot.through P I (R.ex.sub R.root) p h hs hi)
    exact ⟨_,omitted.mpr ⟨g.memV,off⟩,_,List.mem_append.mpr (.inl wv.1),g.otherSpot.flip⟩
  exact ⟨_,omitted.mpr ⟨g.memW,p⟩,_,List.mem_append.mpr (.inl wv.2),g.otherSpot⟩

end Erasure.Star

#print axioms Erasure.Star.Active.payment
