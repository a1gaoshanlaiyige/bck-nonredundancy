import StarBurst

/-!
# A chart for the exceptional labels

Instead of retaining every new label as a parameter, follow an
uncompleted opposite pair around its square. The starting endpoint
and just three corners recover all eight entries; the other endpoint
is a forced step. Use a separate chart for the hot labels, so these
savings do not have to use the same parameters as the exposure.
-/

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

variable {X F W B : List (Fin n)} {i : Fin t} {q : Nat}

variable {r : List (Fin t)}


open P1.Trace

def Grid.back (g : Grid T U i) : Grid T U i :=
  ⟨g.b,g.y,g.u,g.x,g.a,g.r,g.w,g.v,
    g.memB,g.memY,g.memU,g.memX,g.memA,g.memR,g.memW,g.memV,
    g.bottom,g.top,g.left.rotate.flip,g.right.rotate.flip,g.spot.flip⟩

def Signal (T : Table n t m) (G : List (Fin n)) (x y : Fin n) :=
  ∃ U i, ∃ g : Grid T U i, ∃ s, Shut T U G ∧ g.r ∈ G ∧ Sparse T s ∧
    i ∈ s ∧ ¬ Wedge T G i ∧ g.r = x ∧ g.u = y

theorem Signal.pair (p : Signal T G x y) : Paired T G x y := by
  obtain ⟨U,i,g,s,sh,hr,hs,hi,off,rfl,rfl⟩ := p
  exact (g.wedge_or_cut sh hr hs hi).resolve_left off

theorem Signal.flip (p : Signal T G x y) : Signal T G y x := by
  obtain ⟨U,i,g,s,sh,hr,hs,hi,off,rfl,rfl⟩ := p
  exact ⟨U,i,g.back,s,sh,g.link _ sh hr,hs,hi,off,rfl,rfl⟩

theorem Signal.mem (p : Signal T G x y) : x ∈ G := by
  obtain ⟨U,i,g,s,sh,hr,hs,hi,off,rfl,rfl⟩ := p
  exact hr

def Hot (T : Table n t m) (G : List (Fin n)) (x : Fin n) := ∃ y, Signal T G x y

def ActivePair (T : Table n t m) (G V : List (Fin n)) :=
  ∃ x ∈ V, ∃ y, y ∉ V ∧ Signal T G x y

theorem Exposure.three (h : Exposure T G V D) (hx : x ∈ V)
    (fresh : y ∉ V) (p : Signal T G x y) :
    ∃ X E B : List (Fin n), Exposure T G X E ∧ V ⊆ X ∧
      2*E.length + V.length + 1 ≤ 2*D.length + X.length ∧
      V.length < X.length ∧ B.length ≤ 3 ∧
      ∀ f, Space T (List.finRange t) f → Zero B f → f x = 0 →
        ∀ a ∈ X, a ∉ V → f a = 0 := by
  obtain ⟨U,i,g,s,sh,hr,hs,hi,off,rfl,rfl⟩ := p
  obtain ⟨x,a,r,b,y,u,w,v⟩ := g.inside sh hr
  have on := (g.spot i).mpr rfl
  have nu (z) (old : T.w i z = false) : g.u ≠ z :=
    fun e => by rw [←e,on.2] at old; contradiction
  have uw : g.u ≠ g.w := fun e =>
    off ⟨_,x,_,r,_,u,_,a,_,b,g.top.flip,e.symm ▸ g.left.flip,g.spot⟩
  have uv : g.u ≠ g.v := fun e =>
    off ⟨_,a,_,r,_,u,_,x,_,y,g.top.rotate,e.symm ▸ g.right.flip,g.spot⟩
  let W := [g.x,g.a,g.b,g.y,g.r,g.w,g.v]
  have sw : W ⊆ G := by simp [W,x,a,b,y,r,w,v]
  have out : g.u ∉ W := by
    simp [W,nu _ (g.top.flip.blocked on.1),nu _ (g.top.rotate.blocked on.1),
      nu _ (g.bottom.flip.blocked on.2),nu _ (g.bottom.rotate.blocked on.2),
      (g.spot.ne hs hi).symm,uw,uv]
  obtain ⟨X,E,h',⟨hv,hcost⟩,sub,shut⟩ := h.spread W sw
  have sx := shut _ (hv hx) g.x (by simp [W]) g.a (by simp [W]) g.top.rotate.rotate
  have sa := shut _ (hv hx) g.a (by simp [W]) g.x (by simp [W]) g.top.rotate.rotate.flip
  have sb := shut _ sx g.b (by simp [W]) g.w (by simp [W]) g.left
  have sy := shut _ sa g.y (by simp [W]) g.v (by simp [W]) g.right
  have ne : g.u ∉ X := fun q => (List.mem_append.mp (sub q)).elim fresh out
  have lo := size_of_subset h.nd hv
  refine ⟨g.u::X,E,[g.x,g.b,g.y],⟨List.nodup_cons.mpr ⟨ne,h'.nd⟩,?_,by simp,
    List.subset_cons_of_subset _ h'.inside,?_⟩,List.subset_cons_of_subset _ hv,
    by rw [List.length_cons];omega,by rw [List.length_cons];omega,by simp,?_⟩
  · intro z hz
    exact (List.mem_cons.mp hz).elim (fun eq => eq.symm ▸ u) (fun g => h'.sub g)
  · intro f hf hz z seen
    have p := h'.chart f hf hz
    rcases List.mem_cons.mp seen with rfl|t
    · have q := hf.sum g.bottom
      rw [p _ sb,p _ sy] at q
      grind
    exact p _ t
  intro f hf hz fr c hc nc
  have seen : c ∈ g.u::W :=
    List.mem_cons.mpr ((List.mem_cons.mp hc).imp_right fun k =>
      (List.mem_append.mp (sub k)).resolve_left nc)
  simp only [W,List.mem_cons,List.not_mem_nil,or_false] at seen
  have fx := hz g.x (by simp)
  have fb := hz g.b (by simp)
  have fy := hz g.y (by simp)
  have p₁ := hf.sum g.top
  have p₂ := hf.sum g.left
  have p₃ := hf.sum g.right
  have p₄ := hf.sum g.bottom
  grind

def LocalFrame (T : Table n t m) (G V : List (Fin n)) (b : Nat) :=
  ∃ B : List (Fin n), B.length ≤ b ∧
    ∀ f, Space T (List.finRange t) f → Zero B f →
      (∀ x ∈ V, Hot T G x → f x = 0) → ∀ y, Hot T G y → f y = 0

theorem LocalFrame.next {p q : Nat} (R : LocalFrame T G X p)
    (B : List (Fin n)) (fee : B.length + p ≤ q)
    (step : ∀ f, Space T (List.finRange t) f → Zero B f →
      (∀ x ∈ V, Hot T G x → f x = 0) →
      ∀ y ∈ X, y ∉ V → Hot T G y → f y = 0) :
    LocalFrame T G V q := by
  obtain ⟨F,cap,h⟩ := R
  refine ⟨B++F,by rw [List.length_append];omega,?_⟩
  intro f hf hz old
  obtain ⟨hb,hf'⟩ := zero_append.mp hz
  apply h f hf hf'
  intro y hy hot
  by_cases e : y ∈ V
  · exact old y e hot
  exact step f hf hb old y hy e hot

noncomputable def hotFee (T : Table n t m) (G V : List (Fin n)) : Nat := by
  classical
  exact if ActivePair T G V then 2 else 0

theorem Tight.load (Z : Tight T G k) (J : Giant T U G k) (h : Exposure T G V D) :
    hotFee T G V ≤ 5*(2*D.length+2-V.length) := by
  unfold hotFee
  split
  · next e =>
      obtain ⟨x,hx,y,ny,p⟩ := e
      obtain ⟨X,E,B,g,_,cost,_⟩ := h.three hx ny p
      have := Z.short J g
      omega
  omega

theorem Tight.hot (Z : Tight T G k) (J : Giant T U G k) {V D : List (Fin n)}
    (h : Exposure T G V D) :
    LocalFrame T G V (5*(2*D.length+2-V.length) - hotFee T G V) := by
  classical
  by_cases done : G ⊆ V
  · refine ⟨[],by simp,?_⟩
    rintro f _ _ old a ⟨y,p⟩
    exact old _ (done p.mem) ⟨y,p⟩
  by_cases wait : ActivePair T G V
  · obtain ⟨x,hx,y,ny,p⟩ := wait
    obtain ⟨X,E,B,g,sub,cost,lo,hi,free⟩ := h.three hx ny p
    have bound := size_of_subset g.nd g.sub
    have cap := Z.short J g
    have fee : hotFee T G V ≤ 2 := by unfold hotFee;split <;> omega
    apply (Z.hot J g).next B (by omega)
    intro f hf hz old a ha na _
    exact free f hf hz (old _ hx ⟨_,p⟩) a ha na
  obtain ⟨X,E,g,⟨sub,cost⟩,lo,hi,sep⟩ := h.cross J.conn done
  have bound := size_of_subset g.nd g.sub
  have prev : hotFee T G V = 0 := by simp [hotFee,wait]
  have recu := Z.hot J g
  by_cases act : ActivePair T G X
  · have pay := Z.load J g
    have fee : hotFee T G X = 2 := by simp [hotFee,act]
    have len := omit_len g.nd h.nd sub
    apply recu.next (without X V) (by omega)
    exact fun f _ hz _ a ha na _ => hz _ (omitted.mpr ⟨ha,na⟩)
  apply recu.next [] (by simp;omega)
  rintro _ _ _ _ a ha na ⟨b,p⟩
  have nb : b ∉ V := fun hb => wait ⟨b,hb,a,na,p.flip⟩
  have hb : b ∈ X := Classical.byContradiction fun nh => act ⟨a,ha,b,nh,p⟩
  have diff : a ≠ b := by
    obtain ⟨W,_,_,ha,hb,_⟩ := p.pair.2.1
    exact fun e => hb (e ▸ ha)
  exact False.elim (sep _ ha na _ hb nb diff p.pair)
termination_by G.length - V.length
decreasing_by all_goals omega

theorem Tight.heat (Z : Tight T G k) (J : Giant T U G k) :
    ∃ B : List (Fin n), B.length ≤ 14 ∧
      ∀ f, Space T (List.finRange t) f → Zero B f → ∀ a, Hot T G a → f a = 0 := by
  classical
  by_cases present : ∃ a, Hot T G a
  · obtain ⟨x,y,p⟩ := present
    have diff : y ≠ x := by
      obtain ⟨W,_,_,ha,hb,_⟩ := p.pair.2.1
      exact fun e => hb (e.symm ▸ ha)
    have init : Exposure T G [x] [x] :=
      ⟨by simp,by simp [p.mem],by simp,List.Subset.refl _,fun _ _ h => h⟩
    have pend : ActivePair T G [x] := ⟨x,by simp,y,by simp [diff],p⟩
    obtain ⟨B,cap,h⟩ := Z.hot J init
    simp [hotFee,pend] at cap
    refine ⟨x::B,by rw [List.length_cons];omega,?_⟩
    intro f hf hz
    exact h f hf (fun y hv => hz y (List.mem_cons_of_mem _ hv)) (fun y hy _ =>
      hz y (List.mem_cons.mpr (.inl (List.mem_singleton.mp hy))))
  exact ⟨[],by simp,fun _ _ _ x h => False.elim (present ⟨x,h⟩)⟩

end Erasure.Star

#print axioms Erasure.Star.Tight.heat
