import PrivateSquare

/-!
# Two different fans are forced

After a first nonlinear row, replace one redundant column by its unit
indicator. Homogeneous functionals still read all the original columns,
and now also all five joint states of the first fan. Thus a second
nonlinear fan must be able to separate two equal first-fan states.
-/

namespace Erasure.Star
open Latin P1.Spread
variable {n t : Nat} {m : Fin t → Mode} {T : Table n t m}
    {U V L : List (Fin n)} {i j h k : Fin t} {x y a b z d e : Fin n}

open P1.Trace

structure Twin (T : Table n t m) (U : List (Fin n)) (i : Fin t) where
  z : Fin n
  x : Fin n
  a : Fin n
  y : Fin n
  b : Fin n
  hz : z ∈ U
  hx : x ∈ U
  ha : a ∈ U
  hy : y ∈ U
  hb : b ∈ U
  nd : [z,x,a,y,b].Nodup
  l : Triple T z x a
  r : Triple T z y b
  p : Spot T i x y
  free : ¬Pin (row T) i

theorem Reps.fan8 (u : Reps T U) (hn : n ≤ 8) (ht : 8 ≤ t)
    (free : ¬Pin (Star.row T) i) (g : Grid T U i) : Nonempty (Twin T U i) := by
  obtain ⟨z,hz,a,ha,b,hb,l,r,nd⟩ := g.fan8 u free hn ht
  exact ⟨⟨z,g.r,a,g.u,b,hz,g.memR,ha,g.memU,hb,nd,l,r,g.spot,free⟩⟩

namespace Twin
variable (F : Twin T U i)

def nodes := [F.z,F.x,F.a,F.y,F.b]

theorem sub : F.nodes ⊆ U := by
  intro x hx
  simp [nodes] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact F.hz
  · exact F.hx
  · exact F.ha
  · exact F.hy
  exact F.hb

def boost (j : Fin t) (v : Fin n) :=
  if v = F.b then bit (T.w j F.x && T.w j F.y) else row T j v

def undo (f : Fin n → Rat) (v : Fin n) :=
  if v = F.b then f F.x + f F.a - f F.y else f v

theorem fresh : F.x ≠ F.b ∧ F.a ≠ F.b ∧ F.y ≠ F.b ∧ F.z ≠ F.b := by
  have nd := F.nd
  simp at nd
  grind

theorem restore (j : Fin t) : F.undo (F.boost j) = row T j := by
  funext v
  by_cases e : v = F.b
  · obtain ⟨f,g,h,_⟩ := F.fresh
    have left := (total_one _ _ _ _ j).mpr (F.l j)
    have right := (total_one _ _ _ _ j).mpr (F.r j)
    unfold total at left right
    simp only [undo,boost,e,if_true,f,g,h,if_false]
    grind
  simp [undo,boost,e]

theorem upgrade (p : Pin (row T) j) : Pin F.boost j := by
  obtain ⟨f,h,g⟩ := p
  refine ⟨fun v => f (F.undo v),?_,by intro k; simp [F.restore,g]⟩
  intro v w c
  have eq : F.undo (axpy v w c) = axpy (F.undo v) (F.undo w) c := by
    funext a
    unfold undo axpy
    split <;> grind
  dsimp only
  rw [eq,h]

def shape (j : Fin t) := (T.w j F.z,T.w j F.x,T.w j F.y)

theorem shaped (e : F.shape j = F.shape k) :
    ∀ v ∈ F.nodes, T.w j v = T.w k v := by
  simp only [shape,Prod.mk.injEq] at e
  have a := F.l.tail e.1 e.2.1
  have b := F.r.tail e.1 e.2.2
  simp [nodes,e.1,e.2.1,e.2.2,a,b]

private def value (s : Bool × Bool × Bool) (z x a y b : Rat) :=
  if s.1 then z else
  if s.2.1 then (if s.2.2 then b else x - b) else
  if s.2.2 then y - b else a - y + b

private theorem eval_value : ∀ z x a y b z' x' a' y' b' : Bool,
    one z x a → one z y b → one z' x' a' → one z' y' b' →
    (value (z,x,y) (bit z') (bit x') (bit a') (bit y') (bit (x' && y')) = 0 ↔
      (z,x,y) ≠ (z',x',y')) := by
  intro z x a y b z' x' a' y' b' o p o' p'
  cases z <;> cases x <;> cases a <;> simp [one] at o
  all_goals cases y <;> cases b <;> simp [one] at p
  all_goals cases z' <;> cases x' <;> cases a' <;> simp [one] at o'
  all_goals cases y' <;> cases b' <;> simp [one] at p'
  all_goals simp [bit,value] <;> grind

def pay (s : Bool × Bool × Bool) (v : Fin n → Rat) :=
  value s (v F.z) (v F.x) (v F.a) (v F.y) (v F.b)

theorem homogeneous (s : Bool × Bool × Bool) : Hom (F.pay s) := by
  intro v w c
  rcases s with ⟨z,x,y⟩
  cases z <;> cases x <;> cases y <;> simp [pay,value,axpy] <;> grind

theorem read (j k : Fin t) : F.pay (F.shape j) (F.boost k) = 0 ↔ F.shape j ≠ F.shape k := by
  obtain ⟨a,b,c,d⟩ := F.fresh
  simp only [pay,boost,a,b,c,d,if_false,if_true]
  exact eval_value _ _ _ _ _ _ _ _ _ _ (F.l j) (F.r j) (F.l k) (F.r k)

theorem second (u : Reps T U) (hn : n ≤ 8) (ht : 8 ≤ t) (many : n < t) :
    ∃ j, ∃ G : Twin T U j, ¬G.nodes ⊆ F.nodes := by
  have loss : ∃ j, ¬Pin F.boost j :=
    Classical.byContradiction fun f => Nat.not_le.mpr many (pin_bound _ fun j =>
      Classical.byContradiction fun p => f ⟨j,p⟩)
  obtain ⟨j,hj⟩ := loss
  have free : ¬Pin (row T) j := fun h => hj (F.upgrade h)
  rcases u.row j with ⟨_,_,_,_,_,_,p⟩|hg
  · exact False.elim (free (p.pin F.l))
  obtain ⟨g⟩ := hg
  obtain ⟨G⟩ := u.fan8 hn ht free g
  refine ⟨j,G,fun sub => hj ⟨_, F.homogeneous (F.shape j),?_⟩⟩
  intro k
  rw [F.read]
  constructor
  · exact fun h q => h (congrArg F.shape q.symm)
  intro n eq
  have y := (G.p j).mpr rfl
  rw [F.shaped eq _ (sub (by simp [nodes] : G.x ∈ G.nodes)),
      F.shaped eq _ (sub (by simp [nodes] : G.y ∈ G.nodes))] at y
  exact n ((G.p k).mp y)

end Twin
end Erasure.Star

#print axioms Erasure.Star.Twin.second
