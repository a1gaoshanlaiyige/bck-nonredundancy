import PrivateBoost

/-!
# A third arm on two fresh columns

Unpinned nonlinearity forces every pair from opposite arms to occur.
Thus a true triple on distinct columns meeting a fan in two columns
is already contained in that fan. A second fan not contained in the
first must consequently expose two new labels on one true line.
-/

namespace Erasure.Star
open Latin P1.Spread
variable {n t : Nat} {m : Fin t → Mode} {T : Table n t m}
    {U V L : List (Fin n)} {i j h k : Fin t} {x y a b z d e : Fin n}

namespace Twin
variable (F : Twin T U i)

def swap : Twin T U i where
  z := F.z
  x := F.y
  a := F.b
  y := F.x
  b := F.a
  hz := F.hz
  hx := F.hy
  ha := F.hb
  hy := F.hx
  hb := F.ha
  nd := by
    have nd := F.nd
    simp at nd ⊢
    grind
  l := F.r
  r := F.l
  p := F.p.flip
  free := F.free

theorem swapped (x) : x ∈ F.swap.nodes ↔ x ∈ F.nodes := by
  simp [swap,nodes]
  grind

theorem away : ∃ j, T.w j F.x = true ∧ T.w j F.b = true := by
  apply Classical.byContradiction
  intro no
  apply F.free (pin_bit (x := F.x) _)
  intro k
  constructor
  · intro x
    have z := F.l.blocked x
    have r := F.r k
    have b : T.w k F.b = false := by
      cases e : T.w k F.b
      · rfl
      exact False.elim (no ⟨k,x,e⟩)
    rw [z,b] at r
    apply (F.p k).mp
    exact ⟨x,by cases e : T.w k F.y <;> simp [e,one] at r ⊢⟩
  intro eq
  exact ((F.p k).mpr eq).1

theorem low : ∃ j, T.w j F.a = true ∧ T.w j F.b = true := by
  apply Classical.byContradiction
  intro no
  apply F.free
  refine ⟨fun f => f F.y - f F.a,?_,?_⟩
  · intro f g c
    simp only [P1.Trace.axpy]
    grind
  intro j
  have l := F.l j
  have r := F.r j
  have ab : ¬(T.w j F.a = true ∧ T.w j F.b = true) := fun h => no ⟨_,h⟩
  rw [Ne,←F.p j]
  cases hz : T.w j F.z <;> cases hx : T.w j F.x <;> cases ha : T.w j F.a <;>
    simp [hz,hx,ha,one] at l
  all_goals cases hy : T.w j F.y <;> cases hb : T.w j F.b <;>
    simp [hz,ha,hy,hb,one,row,bit] at ab r ⊢ <;> grind

theorem across (p : x = F.x ∨ x = F.a) (q : y = F.y ∨ y = F.b) :
    ∃ j, T.w j x = true ∧ T.w j y = true := by
  rcases p with rfl|rfl <;> rcases q with rfl|rfl
  · exact ⟨i,(F.p i).mpr rfl⟩
  · exact F.away
  · obtain ⟨j,h,k⟩ := F.swap.away
    exact ⟨j,k,h⟩
  exact F.low

theorem closed (u : Reps T U) (hz : z ∈ U) (ne : x ≠ y)
    (hx : x ∈ F.nodes) (hy : y ∈ F.nodes) (p : Triple T x y z) : z ∈ F.nodes := by
  have co {v w} (l : Triple T v w z)
      (left : v = F.x ∨ v = F.a) (right : w = F.y ∨ w = F.b) : False := by
    obtain ⟨k,h,k'⟩ := F.across left right
    exact Bool.noConfusion (h.symm.trans (l.blocked k'))
  have inc {v w c} (l : Triple T v w z) (r : Triple T v w c) (hn : c ∈ F.nodes) :
      z ∈ F.nodes := (u.sep.third hz (F.sub hn) l r).symm ▸ hn
  simp only [nodes,List.mem_cons,List.not_mem_nil] at hx hy
  have neg := co p
  have rev := co p.rotate.flip
  by_cases eq : x = F.z
  · subst x
    rcases hy with e|e|e|e|e|e
    · exact False.elim (ne e.symm)
    · exact inc (e ▸ p) F.l (by simp [nodes])
    · exact inc (e ▸ p) F.l.flip (by simp [nodes])
    · exact inc (e ▸ p) F.r (by simp [nodes])
    · exact inc (e ▸ p) F.r.flip (by simp [nodes])
    exact False.elim e
  by_cases eq' : y = F.z
  · subst y
    rcases hx with e|e|e|e|e|e
    · exact False.elim (eq e)
    · exact inc (e ▸ p.rotate.flip) F.l (by simp [nodes])
    · exact inc (e ▸ p.rotate.flip) F.l.flip (by simp [nodes])
    · exact inc (e ▸ p.rotate.flip) F.r (by simp [nodes])
    · exact inc (e ▸ p.rotate.flip) F.r.flip (by simp [nodes])
    exact False.elim e
  have rest : (x = F.x ∧ y = F.a) ∨ (x = F.a ∧ y = F.x) ∨
      (x = F.y ∧ y = F.b) ∨ (x = F.b ∧ y = F.y) := by grind
  rcases rest with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact inc p F.l.rotate (by simp [nodes])
  · exact inc p F.l.flip.rotate (by simp [nodes])
  · exact inc p F.r.rotate (by simp [nodes])
  exact inc p F.r.flip.rotate (by simp [nodes])

def NewArm := ∃ v ∈ F.nodes, ∃ d ∈ U, ∃ e ∈ U, d ∉ F.nodes ∧ e ∉ F.nodes ∧
    d ≠ e ∧ Triple T v d e

private theorem constancy (u : Reps T U) (stop : ¬F.NewArm)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (ne : x ≠ y) (p : x ≠ z) (q : y ≠ z) (l : Triple T x y z) :
    (x ∈ F.nodes ↔ y ∈ F.nodes) ∧ (x ∈ F.nodes ↔ z ∈ F.nodes) := by
  have move {a b c : Fin n} (hb : b ∈ U) (hc : c ∈ U) (ac : a ≠ c) (bc : b ≠ c)
      (r : Triple T a b c) (ha : a ∈ F.nodes) : b ∈ F.nodes := by
    by_cases cc : c ∈ F.nodes
    · exact F.closed u hb ac ha cc r.flip
    exact Classical.byContradiction fun bb => stop ⟨_,ha,_,hb,_,hc,bb,cc,bc,r⟩
  exact ⟨⟨move hy hz p q l,move hx hz q p l.rotate.flip⟩,
    ⟨move hz hy ne (Ne.symm q) l.flip,move hx hy (Ne.symm q) ne l.rotate.rotate⟩⟩

theorem exposed (u : Reps T U) (hn : n ≤ 8) (ht : 8 ≤ t) (many : n < t) :
    F.NewArm := by
  obtain ⟨_,G,fresh⟩ := F.second u hn ht many
  apply Classical.byContradiction
  intro stop
  have nd := G.nd
  simp at nd
  have l := F.constancy u stop G.hz G.hx G.ha (by grind) (by grind) (by grind) G.l
  have r := F.constancy u stop G.hz G.hy G.hb (by grind) (by grind) (by grind) G.r
  by_cases h : G.z ∈ F.nodes
  · exact fresh (by
      intro v hv
      simp only [nodes,List.mem_cons,List.not_mem_nil] at hv
      grind)
  have sub : G.nodes ⊆ without U F.nodes := by
    intro v hv
    refine omitted.mpr ⟨G.sub hv,?_⟩
    simp only [nodes,List.mem_cons,List.not_mem_nil] at hv
    grind
  have len : 5 + (without U F.nodes).length = U.length := omit_len u.nd F.nd F.sub
  have size : 5 ≤ (without U F.nodes).length := size_of_subset G.nd sub
  have small := u.col_bound
  omega

end Twin

structure Thorn (F : Twin T U i) where
  v : Fin n
  d : Fin n
  e : Fin n
  side : v = F.z ∨ v = F.x ∨ v = F.a
  hd : d ∈ U
  he : e ∈ U
  fd : d ∉ F.nodes
  fe : e ∉ F.nodes
  ne : d ≠ e
  l : Triple T v d e
  first : T.w i d = false

theorem Twin.branch (F : Twin T U i) (p : F.NewArm) :
    ∃ G : Twin T U i, Nonempty (Thorn G) := by
  obtain ⟨v,hv,d,hd,e,he,fd,fe,ne,l⟩ := p
  have make (G : Twin T U i) (side : v = G.z ∨ v = G.x ∨ v = G.a)
      (qd : d ∉ G.nodes) (qe : e ∉ G.nodes) : Nonempty (Thorn G) := by
    cases h : T.w i d
    · exact ⟨⟨v,d,e,side,hd,he,qd,qe,ne,l,h⟩⟩
    exact ⟨⟨v,e,d,side,he,hd,qe,qd,Ne.symm ne,l.flip,l.rotate.rotate.flip.blocked h⟩⟩
  by_cases side : v = F.z ∨ v = F.x ∨ v = F.a
  · exact ⟨F,make F side fd fe⟩
  simp [nodes] at hv
  exact ⟨F.swap,make F.swap (by simp [swap]; grind)
    (fun e => fd ((F.swapped _).mp e)) (fun e => fe ((F.swapped _).mp e))⟩

end Erasure.Star

#print axioms Erasure.Star.Twin.exposed
#print axioms Erasure.Star.Twin.branch
