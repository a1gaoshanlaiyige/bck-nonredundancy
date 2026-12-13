import StarMoves

/-!
# The deleted identity and the top assignment

One finite observation about P1 is checked by reduction in Lean:
take two nontrivial moves from an accepted origin to accepted rows.
If no visible one is lost twice, the gains of both moves vanish at
an accepted fourth row Z, and all coordinates true at both O and Z
have the same first-move bit, we get a contradiction.
-/

namespace Erasure.Star
open P1 (Word Eight evaluate)
variable {D : Type} {k : Nat} {I : List (Fin k)}
    {O Z w : D → Bool} {S : Fin k → D → Bool}

private def permitted : List Word :=
  [(true,false,false,false,false,true,false,true),
   (false,true,false,true,false,false,false,false),
   (false,true,false,false,false,true,true,false),
   (false,false,true,true,false,false,false,true),
   (false,false,true,false,true,false,true,false)]

private theorem listed {w : Word} (h : P1.P w) : w ∈ permitted := by
  simpa only [permitted,List.mem_cons,List.not_mem_nil,or_false] using h

private def slot (e o p q z : Bool) : Bool :=
  (!o || p || q) && (o || (!p && !q) || !z) && (!o || !z || p == e)

private def compatible (e : Bool) (o p q z : Word) : Bool :=
  let (o0,o1,o2,o3,o4,o5,o6,o7) := o
  let (p0,p1,p2,p3,p4,p5,p6,p7) := p
  let (q0,q1,q2,q3,q4,q5,q6,q7) := q
  let (z0,z1,z2,z3,z4,z5,z6,z7) := z
  slot e o0 p0 q0 z0 &&
  slot e o1 p1 q1 z1 &&
  slot e o2 p2 q2 z2 &&
  slot e o3 p3 q3 z3 &&
  slot e o4 p4 q4 z4 &&
  slot e o5 p5 q5 z5 &&
  slot e o6 p6 q6 z6 &&
  slot e o7 p7 q7 z7

set_option synthInstance.maxSize 2048 in
local instance : DecidableEq Word := inferInstance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem certificate :
    ∀ o ∈ permitted, ∀ p ∈ permitted, ∀ q ∈ permitted, ∀ z ∈ permitted, ∀ e : Bool,
       compatible e o p q z = true → p = o ∨ q = o := by
  decide

private theorem compat {c : Eight D} {o p q z : D → Bool} {e : Bool}
    (hs : ∀ x, slot e (o x) (p x) (q x) (z x) = true) :
    compatible e (evaluate o c) (evaluate p c) (evaluate q c) (evaluate z c) = true := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  simp only [compatible,evaluate,hs,Bool.and_self]

theorem at_col {c : Eight D} {σ τ : D → Bool} (eq : evaluate σ c = evaluate τ c)
    {x : D} (mem : x ∈ cols c) : σ x = τ x := by
  rcases c with ⟨a,b,d,e,f,g,h,i⟩
  simp only [evaluate,Prod.mk.injEq] at eq
  simp only [cols,List.mem_cons,List.not_mem_nil,or_false] at mem
  grind

/-- Every gain vanishes at Z. All labels true at both O and Z, if
    there are any, look like a single extra label on all singletons. -/
structure TopLaw (O : D → Bool) (S : Fin k → D → Bool) (Z : D → Bool) : Prop where
  clear : ∀ i x, O x = false → S i x = true → Z x = false
  shared : ∀ i, ∃ bit : Bool, ∀ x, O x = true → Z x = true → S i x = bit

set_option synthInstance.maxSize 8192 in
private theorem slot_of (e o p q z : Bool)
    (sep : o = true → p = false → q = true)
    (clear₁ : o = false → p = true → z = false)
    (clear₂ : o = false → q = true → z = false)
    (share : o = true → z = true → p = e) :
    slot e o p q z = true := by
  revert e o p q z
  decide

/-- No low row can reject a P1 constraint that the origin, all
    singletons and the top assignment accept. -/
theorem top_barrier {c : Eight D} (law : TopLaw O S Z)
    (h : Interp I O S w) (h₀ : P1.P (evaluate O c))
    (hs : ∀ i, P1.P (evaluate (S i) c)) (hz : P1.P (evaluate Z c)) :
    P1.P (evaluate w c) := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨i,hi,j,hj,ne,x,y,hx,hy,hix,hjy,hmemx,hmemy,_⟩ :=
    locate (m := ⟨false,false⟩) (c := c) h h₀ hs fail
  obtain ⟨e,he⟩ := law.shared i
  have comp : compatible e (evaluate O c) (evaluate (S i) c)
      (evaluate (S j) c) (evaluate Z c) = true := by
    apply compat
    intro a
    exact slot_of _ _ _ _ _ ((h a).separate hi hj ne) (law.clear i a) (law.clear j a) (he a)
  rcases certificate _ (listed h₀) _ (listed (hs i)) _ (listed (hs j)) _ (listed hz) e comp
    with he₁|he₂
  · have := at_col he₁ hmemx
    simp [hx,hix] at this
  · have := at_col he₂ hmemy
    simp [hy,hjy] at this

end Erasure.Star

#print axioms Erasure.Star.top_barrier
