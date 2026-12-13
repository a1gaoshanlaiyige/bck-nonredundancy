import PrivatePin

/-!
# A five-column fan in a small nonlinear table

Two rows of an affine square through the two private factors cannot be
disjoint on fewer than seven columns. The resulting two true lines
sharing a vertex have just five possible joint projections.
-/

namespace Erasure.Star
open Latin P1.Spread
variable {n t : Nat} {m : Fin t → Mode} {T : Table n t m}
    {U : List (Fin n)} {i : Fin t} {x y a b z : Fin n}

theorem Spot.apart (p : Spot T i x y) (free : ¬Pin (row T) i)
    (l : Triple T z x a) : z ≠ a ∧ T.w i z = false ∧ T.w i a = false := by
  have hx := ((p i).mpr rfl).1
  refine ⟨?_,l.blocked hx,l.rotate.rotate.flip.blocked hx⟩
  intro q
  obtain ⟨j,hj⟩ := (p.unpinned free).2
  have o := l j
  rw [q,hj] at o
  cases ha : T.w j a <;> simp [one,ha] at o

private theorem fan_nd (u : Reps T U) (hx : x ∈ U) (hy : y ∈ U)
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

theorem Grid.fan (g : Grid T U i) (u : Reps T U) (free : ¬Pin (row T) i)
    (hn : n ≤ 6) :
    ∃ z ∈ U, ∃ a ∈ U, ∃ b ∈ U, Triple T z g.r a ∧ Triple T z g.u b ∧
      [z,g.r,a,g.u,b].Nodup := by
  have make {z a b} (_hz : z ∈ U) (_ha : a ∈ U) (_hb : b ∈ U)
      (l : Triple T z g.r a) (r : Triple T z g.u b) :=
    And.intro l (And.intro r (fan_nd u g.memR g.memU g.spot free l r))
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
  have hw := g.left i
  rw [hx,hb] at hw
  have wt : T.w i g.w = true := by cases e : T.w i g.w <;> simp [one,e] at *
  obtain ⟨tr,tu⟩ := (g.spot i).mpr rfl
  have ru := (g.spot.unpinned free).1
  have nd : [g.r,g.u,g.x,g.a,g.b,g.y,g.w].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind (splits := 30)
  have num := size_of_subset nd (r := List.finRange n) (fun _ _ => List.mem_finRange _)
  simp at num
  omega

private def shapes : List (Option (Bool × Bool)) :=
  [none,some (false,false),some (false,true),some (true,false),some (true,true)]

private def shape (T : Table n t m) (z x y : Fin n) (i : Fin t) :=
  if T.w i z then none else some (T.w i x,T.w i y)

private theorem shape_hit (i : Fin t) : shape T z x y i ∈ shapes := by
  unfold shape
  cases T.w i z <;> cases T.w i x <;> cases T.w i y <;> simp [shapes]

private theorem shape_inj (l : Triple T z x a) (r : Triple T z y b)
    {j k : Fin t} (h : shape T z x y j = shape T z x y k) :
    ∀ v ∈ [z,x,a,y,b], T.w j v = T.w k v := by
  have hx : T.w j z = T.w k z ∧ T.w j x = T.w k x ∧ T.w j y = T.w k y := by
    unfold shape at h
    cases hj : T.w j z <;> cases hk : T.w k z <;> simp [hj,hk] at h ⊢
    · exact h
    rw [l.rotate.flip.blocked hj,l.rotate.flip.blocked hk,
      r.rotate.flip.blocked hj,r.rotate.flip.blocked hk]
    exact ⟨rfl,rfl⟩
  have rest {u v} (l : Triple T z u v) (hu : T.w j u = T.w k u) : T.w j v = T.w k v := by
    have p := l j
    have q := l k
    rw [hx.1,hu] at p
    unfold one at p q
    have eq : (T.w j v).toNat = (T.w k v).toNat := by omega
    cases e : T.w j v <;> cases f : T.w k v <;> simp [e,f] at eq ⊢
  have ha := rest l hx.2.1
  have hb := rest r hx.2.2
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil] at hv
  grind

theorem fan_charge (l : Triple T z x a) (r : Triple T z y b)
    (s : List (Fin t)) (nd : s.Nodup)
    (inj : ∀ j ∈ s, ∀ k ∈ s, (∀ v ∈ [z,x,a,y,b], T.w j v = T.w k v) → j = k) :
    s.length ≤ 5 := by
  exact disjoint_charge s shapes (fun j value => shape T z x y j = value) nd
    (fun j _ => ⟨_,shape_hit j,rfl⟩) (fun j hj k hk _ e f =>
      inj j hj k hk (shape_inj l r (e.trans f.symm)))

end Erasure.Star

#print axioms Erasure.Star.Grid.fan
#print axioms Erasure.Star.fan_charge
