import StarForms

/-!
# Exposure in the true-triple hypergraph

Connectedness is formulated by cuts. Upon encountering two new
columns one may pay for either; upon encountering just one both
its old neighbours already determine it. We keep a chart for each
component separately so that no mixed coordinate is paid across a cut.
-/

namespace Erasure.Star

open P1.Spread Forest

variable {A : Type} {n t : Nat} {m : Fin t → Mode} {T : Star.Table n t m}
  {s : List (Fin t)} {U G V X D : List (Fin n)} {x a b : Fin n}

noncomputable def without (U V : List A) := keep U fun x => x ∉ V

theorem omitted {U V : List A} {x : A} : x ∈ without U V ↔ x ∈ U ∧ x ∉ V := kept

theorem omit_sub (U V : List A) : without U V ⊆ U := fun _ h => (omitted.mp h).1

theorem omit_nd {U : List A} (V : List A) (nd : U.Nodup) : (without U V).Nodup :=
  List.filter_sublist.nodup nd

theorem omit_cover (U V : List A) : U ⊆ V ++ without U V := by
  intro x hx
  by_cases e : x ∈ V
  · exact List.mem_append.mpr (.inl e)
  exact List.mem_append.mpr (.inr (omitted.mpr ⟨hx,e⟩))

theorem omit_len {U V : List A} (nd : U.Nodup) (nd' : V.Nodup) (sub : V ⊆ U) :
    V.length + (without U V).length = U.length := by
  have f : (V ++ without U V).Nodup := List.nodup_append.mpr
    ⟨nd',omit_nd _ nd,fun _ hx _ hy h => (omitted.mp hy).2 (h ▸ hx)⟩
  have g := size_of_subset nd (omit_cover U V)
  have h := size_of_subset f (show V ++ without U V ⊆ U from fun x hx =>
    (List.mem_append.mp hx).elim (fun h => sub h) (fun h => (omitted.mp h).1))
  simp only [List.length_append] at g h
  omega

theorem strict_sub {U V : List A} (nd : V.Nodup) (sub : V ⊆ U) (ne : ¬ U ⊆ V) :
    V.length < U.length := by
  obtain ⟨x,hx,hv⟩ : ∃ x ∈ U, x ∉ V := Classical.byContradiction fun e =>
    ne (fun x hx => Classical.byContradiction (fun hv => e ⟨x,hx,hv⟩))
  have h := size_of_subset (List.nodup_cons.mpr ⟨hv,nd⟩)
    (show x::V ⊆ U from fun y hy => (List.mem_cons.mp hy).elim (fun e => e.symm ▸ hx)
      (fun h => sub h))
  simpa using h

structure Connected (T : Star.Table n t m) (G : List (Fin n)) : Prop where
  nd : G.Nodup
  pos : 0 < G.length
  cross : ∀ V : List (Fin n), V.Nodup → V ⊆ G → 0 < V.length → ¬ G ⊆ V →
    ∃ x ∈ V, ∃ a ∈ G, a ∉ V ∧ ∃ b ∈ G, Triple T x a b

theorem Shut.minus (sG : Shut T U G) (sX : Shut T U X) (g : G ⊆ U) :
    Shut T U (without G X) := by
  intro x hx y hy z hz l
  obtain ⟨h₁,h₂⟩ := omitted.mp hx
  exact omitted.mpr ⟨sG _ h₁ _ hy _ hz l,
    fun e => h₂ (sX _ e _ (g h₁) _ hz l.rotate.flip)⟩

theorem Shut.component {V : List (Fin n)} (sh : Shut T U V) (sub : V ⊆ U) (nd : V.Nodup) (pos : 0 < V.length) :
    ∃ G : List (Fin n), G ⊆ V ∧ Shut T U G ∧ Connected T G := by
  by_cases existsCut : ∃ X : List (Fin n), X.Nodup ∧ X ⊆ V ∧ 0 < X.length ∧
      ¬ V ⊆ X ∧ Shut T U X
  · obtain ⟨X,nx,hx,hp,ne,sx⟩ := existsCut
    have decrease := strict_sub nx hx ne
    obtain ⟨G,hg,a,b⟩ := sx.component (hx.trans sub) nx hp
    exact ⟨G,hg.trans hx,a,b⟩
  refine ⟨V,List.Subset.refl _,sh,nd,pos,?_⟩
  intro X nx hx hp ne
  apply Classical.byContradiction
  intro none
  apply existsCut
  refine ⟨X,nx,hx,hp,ne,?_⟩
  intro x h y hy z hz l
  exact Classical.byContradiction fun out =>
    none ⟨x,h,y,sh _ (hx h) _ hy _ hz l,out,z,sh _ (hx h) _ hz _ hy l.flip,l⟩
termination_by V.length
decreasing_by omega

/-- A single crossing triple needs at most half as many new determining
    coordinates as newly exposed columns. -/
theorem ChartOn.reach (c : ChartOn T s V D) (sub : V ⊆ G)
    (nd : V.Nodup) (inside : D ⊆ V)
    (hx : x ∈ V) (ha : a ∈ G) (fresh : a ∉ V) (hb : b ∈ G)
    (e : Triple T x a b) :
    ∃ X E : List (Fin n), X.Nodup ∧ X ⊆ G ∧ V ⊆ X ∧ E ⊆ X ∧ ChartOn T s X E ∧
      V.length < X.length ∧ X.length ≤ V.length+2 ∧
      2*E.length + V.length ≤ 2*D.length + X.length := by
  have up : a::V ⊆ G := fun y hy => (List.mem_cons.mp hy).elim
    (fun eq => eq.symm ▸ ha) (fun h => sub h)
  have nd' := List.nodup_cons.mpr ⟨fresh,nd⟩
  by_cases old : b ∈ a::V
  · refine ⟨a::V,D,nd',up,List.subset_cons_of_subset _ (List.Subset.refl V),
      List.subset_cons_of_subset _ inside,?_,by simp,by simp,by simp⟩
    intro f hf hz y hy
    have v := c f hf hz
    rcases List.mem_cons.mp hy with rfl|h
    · have ex := hf.sum e
      have hv := v x hx
      rcases List.mem_cons.mp old with eq|h
      · rw [eq] at ex; grind
      have := v _ h; grind
    exact v _ h
  refine ⟨b::a::V,a::D,List.nodup_cons.mpr ⟨old,nd'⟩,?_,?_,?_,?_,
    by simp; omega,by simp,by simp; omega⟩
  · intro y hy
    exact (List.mem_cons.mp hy).elim (fun eq => eq.symm ▸ hb) (fun h => up h)
  · exact List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (List.Subset.refl V))
  · intro y hy
    exact List.mem_cons_of_mem _ ((List.mem_cons.mp hy).elim
      (fun e => List.mem_cons.mpr (.inl e)) (fun h => List.mem_cons_of_mem _ (inside h)))
  intro f hf hz y hy
  have v := c f hf (fun x h => hz _ (List.mem_cons_of_mem _ h))
  have e' := hf.sum e
  have ha' := hz a List.mem_cons_self
  have hx' := v x hx
  rcases List.mem_cons.mp hy with rfl|h
  · grind
  rcases List.mem_cons.mp h with rfl|h
  · exact ha'
  exact v _ h

theorem Connected.extend (g : Connected T G)
    {V D : List (Fin n)} (nd : V.Nodup) (sub : V ⊆ G) (pos : 0 < V.length)
    (inside : D ⊆ V) (c : ChartOn T s V D) :
    ∃ L : List (Fin n), L ⊆ G ∧ ChartOn T s G L ∧
      2*L.length + V.length ≤ 2*D.length + G.length := by
  by_cases e : G ⊆ V
  · have len := size_of_subset nd sub
    exact ⟨D,inside.trans sub,fun f hf hz x hx => c f hf hz _ (e hx),by omega⟩
  obtain ⟨x,hx,a,ha,hf,b,hb,l⟩ := g.cross V nd sub pos e
  obtain ⟨X,E,h₁,h₂,_,h₃,h₄,h₅,_,h₆⟩ := c.reach sub nd inside hx ha hf hb l
  have upper := size_of_subset h₁ h₂
  obtain ⟨L,hl,hc,hk⟩ := g.extend h₁ h₂ (by omega) h₃ h₄
  exact ⟨L,hl,hc,by omega⟩
termination_by G.length - V.length
decreasing_by omega

theorem Connected.chart (g : Connected T G) (s : List (Fin t)) :
    ∃ D : List (Fin n), D ⊆ G ∧ ChartOn T s G D ∧ 2*D.length ≤ G.length+1 := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos g.pos
  obtain ⟨D,sub,h,c⟩ := g.extend (V := [x]) (D := [x]) (s := s)
    (by simp) (by simp [hx]) (by simp) (List.Subset.refl _) (fun _ _ h => h)
  exact ⟨D,sub,h,by simp at c; omega⟩

theorem Connected.cheap (g : Connected T G) (s : List (Fin t)) (U : List (Fin n)) :
    ∃ d, Form.Cost T s U G d ∧ 8*d ≤ G.length*(G.length+7) := by
  obtain ⟨D,sub,h,c⟩ := g.chart s
  refine ⟨_,Form.price U h sub,?_⟩
  have e := bin_eq (D.length+1)
  have p := g.pos
  have a := Nat.mul_le_mul c (show 2 * D.length + 2 ≤ G.length + 3 by omega)
  grind

theorem Shut.cost {V : List (Fin n)} {p : Nat} (sh : Shut T U V) (s : List (Fin t))
    (sub : V ⊆ U) (nd : V.Nodup)
    (small : ∀ G : List (Fin n), G ⊆ U → Shut T U G → Connected T G → G.length ≤ p) :
    ∃ d, Form.Cost T s U V d ∧ 8*d ≤ V.length*(p+7) := by
  by_cases e : V = []
  · subst V
    exact ⟨0,⟨[],by simp,fun _ _ _ _ _ hx => False.elim (by simp at hx)⟩,by simp⟩
  obtain ⟨X,hx,sx,g⟩ := sh.component sub nd (List.length_pos_iff.mpr e)
  have size := small X (hx.trans sub) sx g
  have length := omit_len nd g.nd hx
  have pos := g.pos
  obtain ⟨a,c,h⟩ := g.cheap s U
  obtain ⟨b,d,f⟩ := (sh.minus sx sub).cost s ((omit_sub _ _).trans sub) (omit_nd _ nd) small
  refine ⟨a+b,c.join d (omit_cover V X) sx,?_⟩
  have z := Nat.mul_le_mul_left X.length (Nat.add_le_add_right size 7)
  rw [←length,Nat.add_mul]
  omega
termination_by V.length
decreasing_by omega

theorem Shut.local_cost {V : List (Fin n)} {p : Nat} (sh : Shut T U V) (s : List (Fin t))
    (sub : V ⊆ U) (nd : V.Nodup)
    (small : ∀ G : List (Fin n), G ⊆ V → Shut T U G → Connected T G → G.length ≤ p) :
    ∃ d, Form.Cost T s U V d ∧ 8*d ≤ V.length*(p+7) := by
  by_cases e : V = []
  · subst V
    exact ⟨0,⟨[],by simp,fun _ _ _ _ _ hx => False.elim (by simp at hx)⟩,by simp⟩
  obtain ⟨X,hx,sx,g⟩ := sh.component sub nd (List.length_pos_iff.mpr e)
  have size := small X hx sx g
  have length := omit_len nd g.nd hx
  have pos := g.pos
  obtain ⟨a,c,h⟩ := g.cheap s U
  obtain ⟨b,d,f⟩ := (sh.minus sx sub).local_cost s ((omit_sub _ _).trans sub) (omit_nd _ nd)
    (fun _ hg => small _ (hg.trans (omit_sub _ _)))
  refine ⟨a+b,c.join d (omit_cover V X) sx,?_⟩
  have z := Nat.mul_le_mul_left X.length (Nat.add_le_add_right size 7)
  rw [←length,Nat.add_mul]
  omega
termination_by V.length
decreasing_by omega

theorem Reps.giant (u : Reps T U) {k : Nat} (hk : 30 ≤ k) (hn : n ≤ 2*k+2)
    (large : Anchor.bin k ≤ t) :
    ∃ G : List (Fin n), G ⊆ U ∧ Shut T U G ∧ Connected T G ∧
      2*k ≤ G.length+11 := by
  apply Classical.byContradiction
  intro none
  have width (G : List (Fin n)) (h : G ⊆ U) (e : Shut T U G) (g : Connected T G) :
      G.length ≤ 2*k-12 := by
    have : ¬ 2*k ≤ G.length+11 := fun f => none ⟨G,h,e,g,f⟩
    omega
  have sh : Shut T U U := fun _ _ _ h _ _ _ => h
  obtain ⟨d,cost,cap⟩ := sh.cost (List.finRange t) (List.Subset.refl _) u.nd width
  have bound := Form.Cost.bound u cost (P1.Ordered.indices t)
  rw [List.length_finRange] at bound
  have total := size_of_subset u.nd (show U ⊆ List.finRange n from fun x _ => List.mem_finRange x)
  rw [List.length_finRange] at total
  let g := 2*k-12+7
  have a := Nat.mul_le_mul_right g (Nat.le_trans total hn)
  have h : (2*k+2)*g + 10 + 6*k = 4*k*k := by
    have he : g+5 = 2*k := by unfold g; omega
    have := congrArg (fun x => (2*k+2)*x) he
    grind
  change 8*d ≤ U.length*g at cap
  have b : 8*Anchor.bin k + 4*k = 4*k*k := by have := bin_eq k; grind
  omega

/-- The parameter is the maximum number of discarded rows. It need
    not be fixed when applying the rank bound. -/
structure Giant (T : Star.Table n t m) (U G : List (Fin n)) (k : Nat) : Prop where
  reps : Reps T U
  small : n ≤ 2*k+2
  large : Anchor.bin k ≤ t
  threshold : 40 ≤ k
  sub : G ⊆ U
  shut : Shut T U G
  conn : Connected T G
  coarse : 2*k ≤ G.length + 11

namespace Giant
variable {k : Nat} (J : Giant T U G k)
include J

theorem left : U.length ≤ 2*k+2 := by
  have ub := size_of_subset J.reps.nd
    (show U ⊆ List.finRange n from fun x _ => List.mem_finRange x)
  rw [List.length_finRange] at ub
  exact Nat.le_trans ub J.small

theorem size : G.length ≤ 2*k+2 :=
  Nat.le_trans (size_of_subset J.conn.nd J.sub) J.left

private theorem initial_rank (nd : s.Nodup) (cost : t ≤ s.length)
    (h : ChartOn T s G D) (sub : D ⊆ G) : k ≤ D.length+1 := by
  let V := without U G
  have rem : V.length ≤ 13 := by
    have ub := J.left
    have lo := J.coarse
    have len := omit_len J.reps.nd J.conn.nd J.sub
    unfold V
    omega
  have a := Form.price U h sub
  have sh : Shut T U U := fun _ _ _ h _ _ _ => h
  obtain ⟨d,b,p⟩ := (sh.minus J.shut (List.Subset.refl U)).local_cost (p:=13) s
    (omit_sub _ _) (omit_nd _ J.reps.nd) (fun _ sub _ c => Nat.le_trans (size_of_subset c.nd sub) rem)
  have upper := Form.Cost.bound J.reps (a.join b (omit_cover U G) J.shut) nd
  change 8*d ≤ V.length*(13+7) at p
  apply Classical.byContradiction
  intro hn
  have hk := J.threshold
  have ht := J.large
  have limit := Anchor.bin_mono (show D.length+1 ≤ k-1 by omega)
  have e := Anchor.bin_add (k-1) 1
  rw [show k-1+1=k by omega,show Anchor.bin 1 = 0 by decide,Nat.mul_one] at e
  omega

theorem refined : 2*k ≤ G.length+3 ∧ (without U G).length ≤ 5 := by
  obtain ⟨D,sub,h,c⟩ := J.conn.chart (List.finRange t)
  have e := J.initial_rank (P1.Ordered.indices t) (by simp) h sub
  have len := omit_len J.reps.nd J.conn.nd J.sub
  have ub := J.left
  omega

theorem rank (nd : s.Nodup) (cost : t ≤ s.length + 30)
    (h : ChartOn T s G D) (sub : D ⊆ G) : k ≤ D.length+1 := by
  let V := without U G
  have rem : V.length ≤ 5 := J.refined.2
  have a := Form.price U h sub
  have sh : Shut T U U := fun _ _ _ h _ _ _ => h
  obtain ⟨d,b,p⟩ := (sh.minus J.shut (List.Subset.refl U)).local_cost (p:=5) s
    (omit_sub _ _) (omit_nd _ J.reps.nd) (fun _ sub _ c => Nat.le_trans (size_of_subset c.nd sub) rem)
  have upper := Form.Cost.bound J.reps (a.join b (omit_cover U G) J.shut) nd
  change 8*d ≤ V.length*(5+7) at p
  apply Classical.byContradiction
  intro hn
  have hk := J.threshold
  have ht := J.large
  have limit := Anchor.bin_mono (show D.length+1 ≤ k-1 by omega)
  have e := Anchor.bin_add (k-1) 1
  rw [show k-1+1=k by omega,show Anchor.bin 1 = 0 by decide,Nat.mul_one] at e
  omega

/-- Deficit already spent on an exposed prefix. -/
theorem local_cost (nd : V.Nodup) (sub : V ⊆ G) (pos : 0 < V.length)
    (inside : D ⊆ V) (h : ChartOn T (List.finRange t) V D) :
    V.length ≤ 2*D.length + 4 := by
  obtain ⟨L,part,chart,cost⟩ := J.conn.extend nd sub pos inside h
  have r := J.rank (P1.Ordered.indices t) (by simp) chart part
  have sz := J.size
  omega

end Giant
end Erasure.Star

#print axioms Erasure.Star.Reps.giant
#print axioms Erasure.Star.Giant.refined
#print axioms Erasure.Star.Giant.local_cost
