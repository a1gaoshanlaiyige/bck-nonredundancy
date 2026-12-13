import PrivateSmall
import StarRim

/-!
# The eight-column alternative

When all four interior entries of a nonlinear test are distinct,
all eight columns are distinct. Its four true lines permit just the
seven matchings of a four-cycle. Otherwise the same two private
factors sit on distinct arms with a common centre.
-/

namespace Erasure.Star
open Latin P1.Spread
variable {n t : Nat} {m : Fin t → Mode} {T : Table n t m}
    {U V L : List (Fin n)} {i j h k : Fin t} {x y a b z d e : Fin n}

theorem Triple.tail (l : Triple T x y z) (hx : T.w i x = T.w j x)
    (hy : T.w i y = T.w j y) : T.w i z = T.w j z := by
  have p := l i
  have q := l j
  rw [hx,hy] at p
  unfold one at p q
  have eq : (T.w i z).toNat = (T.w j z).toNat := by omega
  cases e : T.w i z <;> cases f : T.w j z <;> simp [e,f] at eq ⊢

theorem Reps.track (u : Reps T U) (p : ∀ v ∈ U, T.w i v = T.w j v) : i = j := by
  apply T.unique
  funext v
  obtain ⟨v',hv',e⟩ := u.cover v
  rw [e,e j,p v' hv']

theorem Reps.col_bound (u : Reps T U) : U.length ≤ n := by
  simpa using size_of_subset u.nd (r := List.finRange n) (fun _ _ => List.mem_finRange _)

private def matchings : List (Bool × Bool × Bool × Bool) :=
  [(false,false,false,false),(false,true,false,false),(false,false,true,false),
   (true,false,false,false),(false,false,false,true),(true,false,false,true),
   (false,true,true,false)]

private theorem matched (x a b y : Bool) (p : ¬(x = true ∧ a = true))
    (q : ¬(x = true ∧ b = true)) (r : ¬(y = true ∧ a = true))
    (s : ¬(y = true ∧ b = true)) : (x,a,b,y) ∈ matchings := by
  cases x <;> cases a <;> cases b <;> cases y <;> simp [matchings] at *

private theorem matching_bound (g : Grid T U i) (u : Reps T U)
    (all : U ⊆ [g.r,g.u,g.w,g.v,g.x,g.a,g.b,g.y]) : t ≤ 7 := by
  let read (j : Fin t) := (T.w j g.x,T.w j g.a,T.w j g.b,T.w j g.y)
  have q := disjoint_charge (List.finRange t) matchings (fun j v => read j = v)
    (P1.Ordered.indices t) (fun j _ => ⟨_,matched _ _ _ _
      (fun h => Bool.noConfusion (h.1.symm.trans (g.top.blocked h.2)))
      (fun h => Bool.noConfusion (h.1.symm.trans (g.left.blocked h.2)))
      (fun h => Bool.noConfusion (h.2.symm.trans (g.right.blocked h.1)))
      (fun h => Bool.noConfusion (h.2.symm.trans (g.bottom.blocked h.1))),rfl⟩)
  have e : (List.finRange t).length ≤ matchings.length := by
    apply q
    intro j _ k _ v a b
    have eq := a.trans b.symm
    simp only [read,Prod.mk.injEq] at eq
    obtain ⟨hx,ha,hb,hy⟩ := eq
    have hr := g.top.tail hx ha
    have hu := g.bottom.tail hb hy
    have hw := g.left.tail hx hb
    have hv := g.right.tail ha hy
    apply u.track
    intro c hc
    have p := all hc
    simp only [List.mem_cons,List.not_mem_nil] at p
    grind
  simpa [matchings] using e

theorem joint_nd (u : Reps T U) (hx : x ∈ U) (hy : y ∈ U)
    (p : Spot T i x y) (free : ¬Pin (row T) i)
    (l : Triple T z x a) (r : Triple T z y b) :
    [z,x,a,y,b].Nodup := by
  obtain ⟨ne,hz,ha⟩ := p.apart free l
  obtain ⟨ne',_,hb⟩ := p.flip.apart free r
  obtain ⟨tx,ty⟩ := (p i).mpr rfl
  have xy := (p.unpinned free).1
  have ab : a ≠ b := fun e => xy (u.sep.third hx hy l.flip (e.symm ▸ r.flip))
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
  grind

theorem Grid.fan8 (g : Grid T U i) (u : Reps T U) (free : ¬Pin (row T) i)
    (hn : n ≤ 8) (ht : 8 ≤ t) :
    ∃ z ∈ U, ∃ a ∈ U, ∃ b ∈ U, Triple T z g.r a ∧ Triple T z g.u b ∧
      [z,g.r,a,g.u,b].Nodup := by
  have make {z a b} (_hz : z ∈ U) (_ha : a ∈ U) (_hb : b ∈ U)
      (l : Triple T z g.r a) (r : Triple T z g.u b) :=
    And.intro l (And.intro r (joint_nd u g.memR g.memU g.spot free l r))
  by_cases xb : g.x = g.b
  · exact ⟨_,g.memX,_,g.memA,_,g.memY,make g.memX g.memA g.memY g.top.flip
      (xb.symm ▸ g.bottom.flip)⟩
  by_cases xy : g.x = g.y
  · exact ⟨_,g.memX,_,g.memA,_,g.memB,make g.memX g.memA g.memB g.top.flip
      (xy.symm ▸ g.bottom.rotate)⟩
  by_cases ab : g.a = g.b
  · exact ⟨_,g.memA,_,g.memX,_,g.memY,make g.memA g.memX g.memY g.top.rotate
      (ab.symm ▸ g.bottom.flip)⟩
  by_cases ay : g.a = g.y
  · exact ⟨_,g.memA,_,g.memX,_,g.memB,make g.memA g.memX g.memB g.top.rotate
      (ay.symm ▸ g.bottom.rotate)⟩
  have wr : g.w ≠ g.r := fun e => ab (u.sep.third g.memA g.memB g.top.flip
    (e ▸ g.left.flip))
  have wu : g.w ≠ g.u := fun e => xy (u.sep.third g.memX g.memY
    (e ▸ g.left.rotate) g.bottom.flip)
  obtain ⟨xa,hx,ha⟩ := g.spot.apart free g.top.flip
  obtain ⟨by',hb,hy⟩ := g.spot.flip.apart free g.bottom.flip
  have vr : g.v ≠ g.r := fun e => xy (u.sep.third g.memX g.memY g.top.rotate
    (e ▸ g.right.flip))
  have vu : g.v ≠ g.u := fun e => ab (u.sep.third g.memA g.memB
    (e ▸ g.right.rotate) g.bottom.rotate)
  obtain ⟨tr,tu⟩ := (g.spot i).mpr rfl
  obtain ⟨tw,tv⟩ := (g.otherSpot i).mpr rfl
  have ru := (g.spot.unpinned free).1
  have wv := (g.otherSpot.unpinned free).1
  let L := [g.r,g.u,g.w,g.v,g.x,g.a,g.b,g.y]
  have nd : L.Nodup := by
    simp only [L,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind (splits := 45)
  have sub : L ⊆ U := by
    intro c hc
    simp only [L,List.mem_cons,List.not_mem_nil] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|h
    · exact g.memR
    · exact g.memU
    · exact g.memW
    · exact g.memV
    · exact g.memX
    · exact g.memA
    · exact g.memB
    · exact g.memY
    simp at h
  have all : U ⊆ L := by
    apply Classical.byContradiction
    intro miss
    have too := strict_sub nd sub miss
    have bound := u.col_bound
    simp [L] at too
    omega
  have few := matching_bound g u all
  omega

end Erasure.Star

#print axioms Erasure.Star.Grid.fan8
