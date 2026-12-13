import StarSparse

/-!
# Cutting a four-line cycle open

A reserve is a short set of ordinary line steps that determines an
as yet unseen vertex at no cost after the steps have been taken. For
a square with all eight entries distinct, reserve its top rim point
and follow the three other lines from the opposite rim point. The
procedure also works with some corners already identified, as long
as the reserved point is not on one of the other three lines.

A single ordinary growth step cannot expose *both* ends of a private
product for the first time: it would place both ones on one true line.
-/

namespace Erasure.Star
open Forest Latin

variable {n t k : Nat} {m : Fin t → Mode} {T : Star.Table n t m}
  {s : List (Fin t)} {U G V D W : List (Fin n)} {x y a b : Fin n}

def Reserve (T : Star.Table n t m) (G : List (Fin n)) (x y : Fin n) :=
  ∃ W : List (Fin n), W ⊆ G ∧ W.length ≤ 7 ∧ x ∈ W ∧ y ∉ W ∧
    ∀ X : List (Fin n), Shut T W X → x ∈ X →
      ∃ a ∈ X, ∃ b ∈ X, Triple T a b y

def Paired (T : Star.Table n t m) (G : List (Fin n)) (x y : Fin n) :=
  (∃ i, Spot T i x y) ∧ Reserve T G x y ∧ Reserve T G y x

theorem Paired.flip (p : Paired T G x y) : Paired T G y x := by
  obtain ⟨⟨i,h⟩,f,g⟩ := p
  exact ⟨⟨i,h.flip⟩,g,f⟩

theorem Paired.separate (p : Paired T G x y) (a : Fin n) : ¬Triple T a x y := by
  intro l
  obtain ⟨⟨i,h⟩,_⟩ := p
  obtain ⟨hx,hy⟩ := (h i).mpr rfl
  have he := l i
  simp [one,hx,hy] at he

structure Exposure (T : Star.Table n t m) (G V D : List (Fin n)) : Prop where
  nd : V.Nodup
  sub : V ⊆ G
  pos : 0 < V.length
  inside : D ⊆ V
  chart : ChartOn T (List.finRange t) V D

def Extension (V D X E : List (Fin n)) :=
  V ⊆ X ∧ 2*E.length + V.length ≤ 2*D.length + X.length

theorem Exposure.spread (W : List (Fin n)) (sw : W ⊆ G)
    {V D : List (Fin n)} (h : Exposure T G V D) :
    ∃ X E : List (Fin n), Exposure T G X E ∧ Extension V D X E ∧
      X ⊆ V ++ W ∧ Shut T W X := by
  by_cases sh : Shut T W V
  · exact ⟨V,D,h,⟨List.Subset.refl _,by omega⟩,
      fun _ hv => List.mem_append.mpr (.inl hv),sh⟩
  obtain ⟨x,hx,a,ha,fresh,b,hb,e⟩ :
      ∃ x ∈ V, ∃ a ∈ W, a ∉ V ∧ ∃ b ∈ W, Triple T x a b := by
    apply Classical.byContradiction
    intro none
    exact sh fun x hx a ha b hb e => Classical.byContradiction fun f =>
      none ⟨x,hx,a,ha,f,b,hb,e⟩
  have sub : V ⊆ V++W := fun _ hv => List.mem_append.mpr (.inl hv)
  obtain ⟨X,E,nd,sub',old,inside,c,pos,_,cost⟩ := h.chart.reach sub h.nd h.inside hx
    (List.mem_append.mpr (.inr ha)) fresh (List.mem_append.mpr (.inr hb)) e
  have small : X ⊆ G := fun _ hv => (List.mem_append.mp (sub' hv)).elim
    (fun f => h.sub f) (fun f => sw f)
  have up := size_of_subset nd small
  obtain ⟨Y,F,v,⟨lift,cap⟩,sy,shut⟩ :=
    spread W sw (V := X) (D := E) ⟨nd,small,by omega,inside,c⟩
  refine ⟨Y,F,v,⟨old.trans lift,by omega⟩,?_,shut⟩
  intro z hz
  exact (List.mem_append.mp (sy hz)).elim (fun f => sub' f)
    (fun f => List.mem_append.mpr (.inr f))
termination_by G.length - V.length
decreasing_by omega

theorem Exposure.reserve (h : Exposure T G V D) (hx : x ∈ V)
    (hy : y ∈ G) (fresh : y ∉ V) (cut : Reserve T G x y) :
    ∃ X E : List (Fin n), Exposure T G X E ∧ V ⊆ X ∧
      2*E.length + V.length + 1 ≤ 2*D.length + X.length ∧
      V.length < X.length ∧ X.length ≤ V.length+7 := by
  obtain ⟨W,sw,short,hxw,out,plan⟩ := cut
  obtain ⟨X,E,h',⟨hv,hcost⟩,sub,shut⟩ := h.spread W sw
  obtain ⟨a,ha,b,hb,e⟩ := plan X shut (hv hx)
  have ne : y ∉ X := fun q => (List.mem_append.mp (sub q)).elim fresh out
  have cutsize : X ⊆ V ++ W.erase x := by
    intro i hi
    by_cases e : i = x
    · subst i; exact List.mem_append.mpr (.inl hx)
    exact List.mem_append.mpr ((List.mem_append.mp (sub hi)).imp id
      (fun f => (List.mem_erase_of_ne e).mpr f))
  have l := size_of_subset h'.nd cutsize
  rw [List.length_append,List.length_erase_of_mem hxw] at l
  have u := size_of_subset h.nd hv
  refine ⟨y::X,E,⟨List.nodup_cons.mpr ⟨ne,h'.nd⟩,?_,by simp,
    List.subset_cons_of_subset _ h'.inside,?_⟩,List.subset_cons_of_subset _ hv,
    by rw [List.length_cons];omega,by rw [List.length_cons];omega,by rw [List.length_cons];omega⟩
  · intro z hz
    exact (List.mem_cons.mp hz).elim (fun eq => eq.symm ▸ hy) (fun g => h'.sub g)
  intro f hf hz z hs
  have w := h'.chart f hf hz
  rcases List.mem_cons.mp hs with rfl|g
  · have q := hf.sum e
    rw [w _ ha,w _ hb] at q
    grind
  exact w _ g

def Pending (T : Star.Table n t m) (G V : List (Fin n)) :=
  ∃ a ∈ V, ∃ b ∈ G, b ∉ V ∧ Paired T G a b

noncomputable def premium (T : Star.Table n t m) (G V : List (Fin n)) : Nat := by
  classical
  exact if Pending T G V then 0 else 2

def Special (T : Star.Table n t m) (G : List (Fin n)) (a : Fin n) :=
  ∃ b ∈ G, Paired T G a b

def Cover (T : Star.Table n t m) (G V : List (Fin n)) (d : Nat) :=
  ∃ B : List (Fin n), B.length ≤ d ∧ ∀ a ∈ G, a ∉ V → Special T G a → a ∈ B

theorem Cover.step {X : List (Fin n)} {p q : Nat} (h : Cover T G X p)
    (new : List (Fin n)) (pay : new.length + p ≤ q)
    (all : ∀ a ∈ G, a ∉ V → Special T G a → a ∈ X → a ∈ new) :
    Cover T G V q := by
  obtain ⟨B,cap,hit⟩ := h
  refine ⟨new++B,by rw [List.length_append];omega,?_⟩
  intro a ha out g
  by_cases e : a ∈ X
  · exact List.mem_append.mpr (.inl (all _ ha out g e))
  exact List.mem_append.mpr (.inr (hit _ ha e g))

theorem Cover.lift {X : List (Fin n)} {p q : Nat} (h : Cover T G X p)
    (nd : V.Nodup) (nx : X.Nodup) (sub : V ⊆ X)
    (pay : X.length + p ≤ V.length + q) : Cover T G V q := by
  have len := omit_len nx nd sub
  exact h.step (without X V) (by omega)
    (fun a _ out _ e => omitted.mpr ⟨e,out⟩)

theorem Exposure.cross (h : Exposure T G V D) (g : Connected T G) (ne : ¬ G ⊆ V) :
    ∃ X E : List (Fin n), Exposure T G X E ∧ Extension V D X E ∧
      V.length < X.length ∧ X.length ≤ V.length+2 ∧
      ∀ a ∈ X, a ∉ V → ∀ b ∈ X, b ∉ V → a ≠ b → ¬Paired T G a b := by
  obtain ⟨x,hx,a,ha,out,b,hb,line⟩ := g.cross V h.nd h.sub h.pos ne
  have sub : V ⊆ a::b::V :=
    List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (List.Subset.refl _))
  obtain ⟨X,E,nd,part,old,inside,c,pos,lim,cost⟩ := h.chart.reach sub h.nd h.inside hx
    List.mem_cons_self out (List.mem_cons_of_mem _ List.mem_cons_self) line
  refine ⟨X,E,⟨nd,?_,by omega,inside,c⟩,⟨old,cost⟩,pos,lim,?_⟩
  · intro z hz
    rcases List.mem_cons.mp (part hz) with rfl|hh
    · exact ha
    rcases List.mem_cons.mp hh with rfl|f
    · exact hb
    exact h.sub f
  intro p hp np q hq nq diff e
  have f := part hp
  have g' := part hq
  simp only [List.mem_cons,np,nq,or_false] at f g'
  rcases f with rfl|rfl <;> rcases g' with rfl|rfl
  · exact diff rfl
  · exact e.separate x line
  · exact e.separate x line.flip
  exact diff rfl

theorem Giant.collect (J : Giant T U G k) {V D : List (Fin n)} (h : Exposure T G V D) :
    Cover T G V (9 * (2*D.length+4 - V.length) + premium T G V) := by
  classical
  by_cases done : G ⊆ V
  · exact ⟨[],by simp,fun x hx hv => False.elim (hv (done hx))⟩
  by_cases waiting : Pending T G V
  · obtain ⟨a,ha,b,hb,out,p⟩ := waiting
    obtain ⟨X,E,hX,sub,cost,lo,hi⟩ := h.reserve ha hb out p.2.1
    have bound := size_of_subset hX.nd hX.sub
    have cap := J.local_cost hX.nd hX.sub hX.pos hX.inside hX.chart
    have extra : premium T G X ≤ 2 := by unfold premium; split <;> omega
    exact (J.collect hX).lift h.nd hX.nd sub (by omega)
  obtain ⟨X,E,hX,⟨sub,cost⟩,lo,hi,sep⟩ := h.cross J.conn done
  have bound := size_of_subset hX.nd hX.sub
  have prev : premium T G V = 2 := by simp [premium,waiting]
  have recu := J.collect hX
  by_cases new : Pending T G X
  · have next : premium T G X = 0 := by simp [premium,new]
    exact recu.lift h.nd hX.nd sub (by omega)
  have next : premium T G X ≤ 2 := by unfold premium; split <;> omega
  apply recu.step [] (by simp;omega)
  intro a ha fresh special added
  obtain ⟨b,hb,p⟩ := special
  have old : b ∉ V := fun e => waiting ⟨b,e,a,ha,fresh,p.flip⟩
  have inside : b ∈ X := Classical.byContradiction fun e => new ⟨a,added,b,hb,e,p⟩
  have diff : a ≠ b := by
    obtain ⟨W,_,_,ha,hb,_⟩ := p.2.1
    exact fun e => hb (e ▸ ha)
  exact False.elim (sep _ added fresh _ inside old diff p)
termination_by G.length - V.length
decreasing_by all_goals omega

theorem Giant.exceptions (J : Giant T U G k) :
    ∃ B : List (Fin n), B.length ≤ 46 ∧ ∀ a ∈ G, Special T G a → a ∈ B := by
  classical
  by_cases present : ∃ a ∈ G, Special T G a
  · obtain ⟨a,ha,b,hb,p⟩ := present
    have diff : b ≠ a := by
      obtain ⟨W,_,_,ha,hb,_⟩ := p.2.1
      exact fun e => hb (e.symm ▸ ha)
    have init : Exposure T G [a] [a] :=
      ⟨by simp,by simp [ha],by simp,List.Subset.refl _,fun _ _ h => h⟩
    have pend : Pending T G [a] :=
      ⟨a,List.mem_singleton.mpr rfl,b,hb,by simp [diff],p⟩
    obtain ⟨B,cap,f⟩ := J.collect init
    simp [premium,pend] at cap
    refine ⟨a::B,by rw [List.length_cons];omega,?_⟩
    intro x hx spec
    by_cases eq : x = a
    · exact List.mem_cons.mpr (.inl eq)
    exact List.mem_cons_of_mem _ (f x hx (by simp [eq]) spec)
  exact ⟨[],by simp,fun x hx spec => False.elim (present ⟨x,hx,spec⟩)⟩

end Erasure.Star

#print axioms Erasure.Star.Giant.collect
#print axioms Erasure.Star.Giant.exceptions
