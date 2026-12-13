import PrivateStrong

/-!
# The active part of an almost full star

Expose the centre and all vertices outside its arms. Whenever a
non-central triple touches a fresh arm, expose its other two arms first
(at most two parameters); the last arm is determined for free. Thus
the additional parameters are bounded by the initial slack in the
local rank inequality, even if the uncovered arms are very numerous.
-/

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

variable {X F W B : List (Fin n)} {i : Fin t} {q : Nat}

structure Active (T : Table n t m) (G : List (Fin n)) (E : List (Edge n)) (z : Fin n)
    (V D : List (Fin n)) : Prop where
  ex : Exposure T G V D
  nd : D.Nodup
  root : z ∈ V
  rest : ∀ x ∈ G, x ∉ V → Adj E z x
  shut : ∀ e ∈ arms E z, ∀ x, e x → x ∈ V → x ≠ z → Inside V e

namespace Active

theorem start (P : Pool T G E) (hz : z ∈ G) (I : Indexing T G E z d)
    (nd : G.Nodup) :
    let V := without G I.leaves
    Active T G E z V V := by
  intro V
  have here : z ∈ V := omitted.mpr ⟨hz,fun h => ((I.adj P).mp h).1 rfl⟩
  have n : V.Nodup := omit_nd _ nd
  refine ⟨⟨n,omit_sub _ _,List.length_pos_of_mem here,List.Subset.refl _,fun _ _ h => h⟩,
    n,here,?_,?_⟩
  · intro x hx out
    exact (I.adj P).mp (Classical.byContradiction fun t => out (omitted.mpr ⟨hx,t⟩))
  intro e he x hx hv ne
  obtain ⟨g,a⟩ := in_arms.mp he
  exact False.elim ((omitted.mp hv).2 ((I.adj P).mpr ⟨ne,e,g,a,hx⟩))

theorem partner (R : Active T G E z V D) (P : Pool T G E)
    (ha : a ∈ G) (out : a ∉ V) :
    ∃ e b, ArmAt T G e z a b ∧ b ∉ V := by
  obtain ⟨ne,e,he,hz,h⟩ := R.rest _ ha out
  obtain ⟨b,A⟩ := ((P.mem _).mp he).through hz h (Ne.symm ne)
  exact ⟨_,_,A,fun old => out (R.shut _ (in_arms.mpr ⟨he,hz⟩) _
    A.rotate.rotate.here old (Ne.symm A.xb) _ h)⟩

theorem add_pair (R : Active T G E z V D) (P : Pool T G E)
    (A : ArmAt T G e z a b) (oa : a ∉ V) (ob : b ∉ V)
    (nd : F.Nodup) (keep : D ⊆ F) (sub : F ⊆ a::b::V)
    (rule : ∀ f, Space T (List.finRange t) f → Zero F f → f a = 0) :
    Active T G E z (a::b::V) F := by
  have old : V ⊆ a::b::V := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have ex : Exposure T G (a::b::V) F := by
    refine ⟨List.nodup_cons.mpr ⟨by simp [A.ab,oa],List.nodup_cons.mpr ⟨ob,R.ex.nd⟩⟩,
      ?_,by simp,sub,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact A.ha
      rcases List.mem_cons.mp h with rfl|h
      · exact A.hb
      exact R.ex.sub h
    intro f hf h x hx
    have prev := R.ex.chart f hf (fun _ g => h _ (keep g))
    have az := rule f hf h
    have bz := hf.sum A.line
    rw [prev _ R.root,az] at bz
    rcases List.mem_cons.mp hx with rfl|p
    · exact az
    rcases List.mem_cons.mp p with rfl|p
    · grind
    exact prev _ p
  refine ⟨ex,nd,old R.root,fun x hx no => R.rest x hx (fun t => no (old t)),?_⟩
  intro f hf x hx hv ne y hy
  by_cases seen : x ∈ V
  · exact old (R.shut f hf x hx seen ne _ hy)
  have hxe : e x := by
    rcases List.mem_cons.mp hv with rfl|v
    · exact A.rotate.here
    rw [(List.mem_cons.mp v).resolve_right seen]
    exact A.rotate.rotate.here
  obtain ⟨mem,hz⟩ := in_arms.mp hf
  have ident := P.sep.unique A.hits ((P.mem _).mp mem) A.here hxe hz hx (Ne.symm ne)
  subst f
  rcases (A.mark y).mp hy with rfl|rfl|rfl
  · exact old R.root
  · simp
  simp

theorem prepare (R : Active T G E z V D) (P : Pool T G E)
    (g : Ordinary T G e) (no : ¬e z) (main : e x) (fresh : x ∉ V)
    (side : e a) (ne : x ≠ a) :
    ∃ X F, Active T G E z X F ∧ V ⊆ X ∧ D ⊆ F ∧ x ∉ X ∧ a ∈ X ∧
      F.length ≤ D.length+1 ∧ X.length + 2*D.length = V.length + 2*F.length := by
  by_cases seen : a ∈ V
  · exact ⟨V,D,R,List.Subset.refl _,List.Subset.refl _,fresh,seen,by omega,rfl⟩
  obtain ⟨f,b,A,ob⟩ := R.partner P (g.in_G side) seen
  have xb : x ≠ b := by
    intro h
    have eq := P.sep.unique g A.hits main side (h.symm ▸ A.rotate.rotate.here)
      A.rotate.here ne
    exact no (eq.symm ▸ A.here)
  have sf : D ⊆ a::D := List.subset_cons_of_subset _ (List.Subset.refl _)
  have sV : V ⊆ a::b::V := List.subset_cons_of_subset _ (List.subset_cons_of_subset _
    (List.Subset.refl _))
  have nf := List.nodup_cons.mpr ⟨show a ∉ D from fun h => seen (R.ex.inside h),R.nd⟩
  refine ⟨_,_,R.add_pair P A seen ob nf sf ?_ (fun _ _ h => h _ List.mem_cons_self),
    sV,sf,by simp [ne,xb,fresh],by simp,by simp,by simp;omega⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl|h
  · simp
  exact sV (R.ex.inside h)

def Ready (E : List (Edge n)) (z : Fin n) (V : List (Fin n)) :=
  ∀ e ∈ E, ¬ e z → Inside V e

theorem step (R : Active T G E z V D) (P : Pool T G E)
    (more : ¬ Ready E z V) :
    ∃ X F, Active T G E z X F ∧ V ⊆ X ∧ D ⊆ F ∧ V.length < X.length ∧
      F.length ≤ D.length+2 ∧ X.length + 2*D.length = V.length + 2*F.length + 2 := by
  obtain ⟨e,he,no,x,hx,out⟩ :
      ∃ e ∈ E, ¬e z ∧ ∃ x, e x ∧ x ∉ V := by
    apply Classical.byContradiction
    exact fun h => more fun e he no x hx =>
      Classical.byContradiction fun p => h ⟨_,he,no,_,hx,p⟩
  have g := (P.mem _).mp he
  obtain ⟨a,b,A⟩ := g.at_vertex hx
  obtain ⟨Y,L,R₁,y₁,l₁,o₁,ha,fee₁,c₁⟩ :=
    R.prepare P g no hx out A.rotate.here A.xa
  obtain ⟨X,F,R₂,y₂,l₂,o₂,hb,fee₂,c₂⟩ :=
    R₁.prepare P g no hx o₁ A.rotate.rotate.here A.xb
  obtain ⟨f,u,Q,ou⟩ := R₂.partner P A.hx o₂
  have sub : X ⊆ x::u::X :=
    List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (List.Subset.refl _))
  have ready : ∀ v, Space T (List.finRange t) v → Zero F v → v x = 0 := by
    intro v hv zero
    have p := R₂.ex.chart v hv zero
    have c := hv.sum A.line
    rw [p a (y₂ ha),p b hb] at c
    grind
  have lift := R₂.add_pair P Q o₂ ou R₂.nd (List.Subset.refl _) (R₂.ex.inside.trans sub) ready
  have grow := size_of_subset R.ex.nd (y₁.trans y₂)
  exact ⟨_,_,lift,(y₁.trans y₂).trans sub,l₁.trans l₂,
    by rw [List.length_cons,List.length_cons];omega,by omega,
    by rw [List.length_cons,List.length_cons];omega⟩

theorem collect (J : Giant T U G k) (P : Pool T G E) {V D : List (Fin n)} (R : Active T G E z V D) :
    ∃ X F, Active T G E z X F ∧ V ⊆ X ∧ D ⊆ F ∧ Ready E z X ∧
      F.length + V.length ≤ 3*D.length+4 := by
  by_cases done : Ready E z V
  · have c := J.local_cost R.ex.nd R.ex.sub R.ex.pos R.ex.inside R.ex.chart
    exact ⟨_,_,R,List.Subset.refl _,List.Subset.refl _,done,by omega⟩
  obtain ⟨Y,L,E',sub,inside,grow,fee,c⟩ := R.step P done
  have small := size_of_subset E'.ex.nd E'.ex.sub
  obtain ⟨X,F,r,s,f,ok,fin⟩ := collect J P E'
  exact ⟨X,F,r,sub.trans s,inside.trans f,ok,by omega⟩
termination_by G.length - V.length
decreasing_by omega

end Active
end Erasure.Star

#print axioms Erasure.Star.Active.collect
