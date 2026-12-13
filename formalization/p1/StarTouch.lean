import StarPayments

/-!
# The part incident to a residual label

It suffices to activate a noncentral line that already has an
active endpoint. Its second endpoint costs at most one parameter,
and its third is free. The number of extra parameters is therefore
at most one half the slack in the local exposure inequality.
-/

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

variable {X F W B : List (Fin n)} {i : Fin t} {q : Nat}

namespace Active

def Filled (E : List (Edge n)) (z : Fin n) (V : List (Fin n)) :=
  ∀ e ∈ E, ¬ e z → ∀ y, e y → y ∈ V → Inside V e

theorem crossing (R : Active T G E z V D) (P : Pool T G E)
    (more : ¬ Filled E z V) :
    ∃ X F, Active T G E z X F ∧ V ⊆ X ∧ D ⊆ F ∧ V.length < X.length ∧
      F.length ≤ D.length+1 ∧ X.length + 2*D.length = V.length + 2*F.length + 2 := by
  obtain ⟨e,he,no,y,hy,seen,x,hx,out⟩ :
      ∃ e ∈ E, ¬e z ∧ ∃ y, e y ∧ y ∈ V ∧ ∃ x, e x ∧ x ∉ V := by
    apply Classical.byContradiction
    exact fun h => more fun e he no y hy seen x hx =>
      Classical.byContradiction fun p => h ⟨_,he,no,_,hy,seen,_,hx,p⟩
  have g := (P.mem _).mp he
  obtain ⟨b,A⟩ := g.through hx hy (fun eq => out (eq.symm ▸ seen))
  obtain ⟨X,F,R₂,y₂,l₂,o₂,hb,fee₂,c₂⟩ :=
    R.prepare P g no hx out A.rotate.rotate.here A.xb
  obtain ⟨f,u,Q,ou⟩ := R₂.partner P A.hx o₂
  have sub : X ⊆ x::u::X :=
    List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (List.Subset.refl _))
  have ready : ∀ v, Space T (List.finRange t) v → Zero F v → v x = 0 := by
    intro v hv zero
    have p := R₂.ex.chart v hv zero
    have c := hv.sum A.line
    rw [p y (y₂ seen),p b hb] at c
    grind
  have lift := R₂.add_pair P Q o₂ ou R₂.nd (List.Subset.refl _) (R₂.ex.inside.trans sub) ready
  have grow := size_of_subset R.ex.nd y₂
  exact ⟨_,_,lift,y₂.trans sub,l₂,
    by rw [List.length_cons,List.length_cons];omega,by omega,
    by rw [List.length_cons,List.length_cons];omega⟩

theorem fill (J : Giant T U G k) (P : Pool T G E) {V D : List (Fin n)} (R : Active T G E z V D) :
    ∃ X F, Active T G E z X F ∧ V ⊆ X ∧ D ⊆ F ∧ Filled E z X ∧
      2*F.length + V.length ≤ 4*D.length+4 := by
  by_cases done : Filled E z V
  · have c := J.local_cost R.ex.nd R.ex.sub R.ex.pos R.ex.inside R.ex.chart
    exact ⟨_,_,R,List.Subset.refl _,List.Subset.refl _,done,by omega⟩
  obtain ⟨Y,L,E',sub,inside,grow,fee,c⟩ := R.crossing P done
  have small := size_of_subset E'.ex.nd E'.ex.sub
  obtain ⟨X,F,r,s,f,ok,fin⟩ := fill J P E'
  exact ⟨X,F,r,sub.trans s,inside.trans f,ok,by omega⟩
termination_by G.length - V.length
decreasing_by omega

end Active

theorem Active.closeAll (P : Pool T G E) (R : Active T G E z V D)
    (done : Filled E z V) (A : ArmAt T G e a x b) (ha : a ∈ V) (ne : a ≠ z) :
    x ∈ V := by
  have mem := (P.mem e).mpr A.hits
  by_cases seen : e z
  · exact R.shut e (in_arms.mpr ⟨mem,seen⟩) a A.here ha ne x A.rotate.here
  exact done e mem seen a A.here ha x A.rotate.here

theorem Active.closeRim (P : Pool T G E) (I : Indexing T G E z d)
    (R : Active T G E z V D) (done : Filled E z V)
    (A : ArmAt T G e a x b) (out : x ∉ z::I.leaves) :
    a ∈ V ∧ a ≠ z ∧ b ∈ V ∧ b ≠ z := by
  have mem := (P.mem e).mpr A.hits
  have miss : ¬ e z := fun h =>
    out (List.mem_cons_of_mem _ ((I.adj P).mpr ⟨fun t =>
      out (List.mem_cons.mpr (.inl t)),_,mem,h,A.rotate.here⟩))
  have seen : x ∈ V := Classical.byContradiction fun t =>
    out (List.mem_cons_of_mem _ ((I.adj P).mpr (R.rest _ A.ha t)))
  have small := done e mem miss x A.rotate.here seen
  exact ⟨small a A.here,fun f => miss (f ▸ A.here),small b A.rotate.rotate.here,
    fun f => miss (f ▸ A.rotate.rotate.here)⟩

theorem Active.closePay (J : Giant T U G k) (P : Pool T G E) (I : Indexing T G E z d)
    (R : Active T G E z V D) (done : Filled E z V)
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
      obtain ⟨hb,db,hy,dy⟩ := Active.closeRim P I R done
        (g.spot.flip.arm hs hi b u y g.bottom.flip) off
      exact ⟨R.closeAll P done (g.otherSpot.arm hs hi b w x g.left.rotate) hb db,
        R.closeAll P done (g.otherSpot.flip.arm hs hi y v a g.right.rotate) hy dy⟩
    obtain ⟨hx,dx,ha,da⟩ := Active.closeRim P I R done
      (g.spot.arm hs hi x r a g.top.flip) p
    exact ⟨R.closeAll P done (g.otherSpot.arm hs hi x w b g.left.flip) hx dx,
      R.closeAll P done (g.otherSpot.flip.arm hs hi a v y g.right.flip) ha da⟩
  by_cases p : g.w ∈ z::I.leaves
  · have off : g.v ∉ z::I.leaves := fun h =>
      miss (g.otherSpot.through P I (R.ex.sub R.root) p h hs hi)
    exact ⟨_,omitted.mpr ⟨g.memV,off⟩,_,List.mem_append.mpr (.inl wv.1),g.otherSpot.flip⟩
  exact ⟨_,omitted.mpr ⟨g.memW,p⟩,_,List.mem_append.mpr (.inl wv.2),g.otherSpot⟩

end Erasure.Star
#print axioms Erasure.Star.Active.closePay
