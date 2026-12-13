import CrossCorrection

/-!
# An online ledger of witnesses

A stage stores a retained subset r of the processed tests, one triangular
matrix witness per surviving index, and a space W specifying their
column constraints. The only equations we impose on W are those which
actually join blocks. A lost witness costs a lost block; no charge
depends on the size of the smaller block.
-/

namespace Erasure

open Forest P1.Trace P1.Dynamic
open P1 (Eight)

variable {n t : Nat} {C : Fin t → Eight (Fin n)}

def ends : Eight (Fin n) → Fin n × Fin n
  | (_,_,s,_,_,r,_,_) => (s,r)

/-- After clearing the diagonal, this entry is the only remaining test. -/
theorem entry_test {W : (Fin n → Rat) → Prop} {M : Ready.Mat n}
    (hm : Channel W M) (c : Eight (Fin n)) :
    Test c M ↔ M (ends c) = 0 := by
  rcases c with ⟨x,a,s,b,y,r,w,v⟩
  simp only [Test,ends,hm.diag,Rat.add_zero,Rat.zero_add]
  grind

def agree (u : Table (Fin n)) (x y : Fin n) :=
  ∀ p, u.Flat p → p x = p y

def OK (W : (Fin n → Rat) → Prop) (C : Fin t → Eight (Fin n)) (i : Fin t)
    (M : Ready.Mat n) := Channel W M ∧ M (ends (C i)) = 0

def Fail (W : (Fin n → Rat) → Prop) (C : Fin t → Eight (Fin n)) (i : Fin t)
    (M : Ready.Mat n) := Channel W M ∧ M (ends (C i)) ≠ 0

structure Stage (C : Fin t → Eight (Fin n)) where
  table : Table (Fin n)
  W : (Fin n → Rat) → Prop
  valid : table.Valid n W
  closed : Closed W
  stable : Stable table W
  r : List (Fin t)
  nd : r.Nodup
  inside : ∀ i ∈ r, agree table (ends (C i)).1 (ends (C i)).2
  mat : Fin t → Ready.Mat n
  tri : Tri (OK W C) (Fail W C) r mat

namespace Stage

variable {u v w : Stage C} {V : (Fin n → Rat) → Prop}
         {x y z : Fin n} {p : Fin n → Bool}

theorem clear (u : Stage C) (kill : List (Fin n × Fin n)) :
    ∃ s M, s.Nodup ∧ s ⊆ u.r ∧ u.r.length ≤ s.length + kill.length ∧
      Tri (OK u.W C) (Fail u.W C) s M ∧
      ∀ i ∈ s, ∀ a ∈ kill, M i a = 0 := by
  have h := channel_closed u.closed
  apply clear_tri _ _ _ _ u.r u.nd u.mat u.tri kill
  · intro i
    refine ⟨⟨h.1,rfl⟩,?_⟩
    intro f g k hf hg
    refine ⟨h.2 _ _ k hf.1 hg.1,?_⟩
    simp only [axpy,hf.2,hg.2,Rat.mul_zero,Rat.add_zero]
  · intro i f g k hf hg
    refine ⟨h.2 _ _ k hf.1 hg.1,?_⟩
    simpa only [axpy,hg.2,Rat.mul_zero,Rat.add_zero] using hf.2

/-- V is the actual space available at the current test. -/
structure Next (V : (Fin n → Rat) → Prop) (u v : Stage C) : Prop where
  grow : u.table.Step v.table
  sub : v.r ⊆ u.r
  price : u.r.length + v.table.blocks.length ≤ v.r.length + u.table.blocks.length
  keep : ∀ f, V f → v.W f

theorem Next.trans (a : Next V u v) (b : Next V v w) : Next V u w := by
  have h := a.price
  have k := b.price
  exact ⟨a.grow.trans b.grow,fun _ hh => a.sub (b.sub hh),by omega,b.keep⟩

private theorem split_join (hk : ∀ f, V f → u.W f) (e : Line V x y z)
    (hp : u.table.Flat p) (hx : p x = true) (hy : p y = false) (hz : p z = false) :
    ∃ v, Next V u v ∧ agree v.table x y ∧ agree v.table x z := by
  let D := adjoin u.W x y z
  have hc : Closed D := adjoin_closed u.closed
  obtain ⟨f,hf,hfx,hfy,hfz⟩ := e.live
  have hf' : D f := ⟨hk _ hf,e.sum _ hf⟩
  have el : Line D x y z := ⟨fun _ h => h.2,f,hf',hfx,hfy,hfz⟩
  obtain ⟨b,hb,h₁⟩ := u.valid.cover x
  obtain ⟨t',ht,g,d,hd,hsub,h₂,h₃⟩ :=
    Table.connect hc (u.valid.narrow (fun _ (h : D _) => h.1)) hb h₁ el
  have he : agree t' x y := fun _ h => h _ hd _ (hsub h₁) _ h₂
  have he' : agree t' x z := fun _ h => h _ hd _ (hsub h₁) _ h₃
  have hdrop := g.drop u.valid ht hp (by intro h; have := he _ h; simp [hx,hy] at this)
  obtain ⟨s,M,hs,sub,hl,hm,hzero⟩ := u.clear [(y,z)]
  have changes (i : Fin t) :
      ∃ N, i ∈ s → Channel D N ∧ ∀ a b, p a = p b → N (a,b) = M i (a,b) := by
    by_cases hi : i ∈ s
    · obtain ⟨N,hN⟩ := cross_correction u.closed u.stable hp hx hy hz hf' hfx
        (hm i hi).1.1 (hzero i hi _ (by simp))
      exact ⟨N,fun _ => hN⟩
    exact ⟨M i,fun h => False.elim (hi h)⟩
  let N := fun i => Classical.choose (changes i)
  have eq (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      N i (ends (C j)) = M i (ends (C j)) :=
    ((Classical.choose_spec (changes i)) hi).2 _ _ (u.inside _ (sub hj) p hp)
  have hn : Tri (OK D C) (Fail D C) s N := by
    intro i hi
    have hN : Channel D (N i) := ((Classical.choose_spec (changes i)) hi).1
    refine ⟨⟨hN,?_⟩,fun j hj hj' => ⟨hN,?_⟩⟩
    · rw [eq _ hi _ hi]
      exact (hm _ hi).1.2
    rw [eq _ hi _ hj]
    exact ((hm _ hi).2 _ hj hj').2
  have ins : ∀ i ∈ s, agree t' (ends (C i)).1 (ends (C i)).2 :=
    fun _ hi _ h => u.inside _ (sub hi) _ (g.flat h)
  let v : Stage C := ⟨t',D,ht,hc,u.stable.adjoin g hd (hsub h₁) h₂ h₃,s,hs,ins,N,hn⟩
  simp only [List.length_cons,List.length_nil] at hl
  exact ⟨v,⟨g,sub,show u.r.length + t'.blocks.length ≤ s.length +
    u.table.blocks.length by omega,fun _ h => ⟨hk _ h,e.sum _ h⟩⟩,he,he'⟩

private theorem join_line (hk : ∀ f, V f → u.W f) (e : Line V x y z) :
    ∃ v, Next V u v ∧ agree v.table x y ∧ agree v.table x z := by
  by_cases h : agree u.table x y ∧ agree u.table x z
  · exact ⟨u,⟨Table.Step.refl _,fun _ h => h,Nat.le_refl _,hk⟩,h⟩
  obtain ⟨p,hp,he⟩ : ∃ p, u.table.Flat p ∧ ¬(p x = p y ∧ p x = p z) := by
    apply Classical.byContradiction
    intro h'
    apply h
    exact ⟨fun p hp => Classical.byContradiction fun g => h' ⟨p,hp,fun t => g t.1⟩,
           fun p hp => Classical.byContradiction fun g => h' ⟨p,hp,fun t => g t.2⟩⟩
  have hi : u.table.Flat (fun a => !(p a)) :=
    fun b hb a ha c hc => congrArg Bool.not (hp b hb a ha c hc)
  have swap {p} (hp : u.table.Flat p) (hy : p y = true) (hx : p x = false) (hz : p z = false) :
      ∃ v, Next V u v ∧ agree v.table x y ∧ agree v.table x z := by
    obtain ⟨v,hv,hyx,hyz⟩ := split_join hk e.swap hp hy hx hz
    exact ⟨v,hv,fun _ g => (hyx _ g).symm,fun _ g => (hyx _ g).symm.trans (hyz _ g)⟩
  have rev {p} (hp : u.table.Flat p) (hz : p z = true) (hy : p y = false) (hx : p x = false) :
      ∃ v, Next V u v ∧ agree v.table x y ∧ agree v.table x z := by
    obtain ⟨v,hv,hzy,hzx⟩ := split_join hk e.rev hp hz hy hx
    exact ⟨v,hv,fun _ g => (hzx _ g).symm.trans (hzy _ g),fun _ g => (hzx _ g).symm⟩
  cases hx : p x <;> cases hy : p y <;> cases hz : p z
  · exact False.elim (he ⟨hx.trans hy.symm,hx.trans hz.symm⟩)
  · exact rev hp hz hy hx
  · exact swap hp hy hx hz
  · exact split_join hk e hi (by simp [hx]) (by simp [hy]) (by simp [hz])
  · exact split_join hk e hp hx hy hz
  · exact swap hi (by simp [hy]) (by simp [hx]) (by simp [hz])
  · exact rev hi (by simp [hz]) (by simp [hy]) (by simp [hx])
  exact False.elim (he ⟨hx.trans hy.symm,hx.trans hz.symm⟩)

/-- The three lines x a s, x b w, b y r suffice to bring s and r together. -/
theorem install (hk : ∀ f, V f → u.W f) {i : Fin t}
    (hl : ∀ f, V f → Lines (C i) f)
    (hv : ∃ f, V f ∧ ∀ x, f x ≠ 0) :
    ∃ v, Next V u v ∧ agree v.table (ends (C i)).1 (ends (C i)).2 := by
  obtain ⟨x,a,s,b,y,r,w,z,hc⟩ :
      ∃ x a s b y r w z, C i = (x,a,s,b,y,r,w,z) := by
    rcases C i with ⟨x,a,s,b,y,r,w,z⟩
    exact ⟨_,_,_,_,_,_,_,_,rfl⟩
  rw [hc] at hl ⊢
  obtain ⟨f,hf,hfn⟩ := hv
  have e₁ : Line V x a s :=
    ⟨fun g hg => (hl g hg).1,f,hf,hfn _,hfn _,hfn _⟩
  have e₂ : Line V x b w :=
    ⟨fun g hg => (hl g hg).2.2.1,f,hf,hfn _,hfn _,hfn _⟩
  have e₃ : Line V b y r :=
    ⟨fun g hg => (hl g hg).2.1,f,hf,hfn _,hfn _,hfn _⟩
  obtain ⟨u₁,h₁,_,g₁⟩ := join_line hk e₁
  obtain ⟨u₂,h₂,g₂,_⟩ := join_line h₁.keep e₂
  obtain ⟨u₃,h₃,_,g₃⟩ := join_line h₂.keep e₃
  refine ⟨u₃,(h₁.trans h₂).trans h₃,?_⟩
  intro p hp
  have hp' := h₃.grow.flat hp
  exact ((g₁ p (h₂.grow.flat hp')).symm.trans (g₂ p hp')).trans (g₃ p hp)

private theorem empty_block {M : Ready.Mat n} (h : Channel u.W M)
    (hz : ∀ a ∈ u.table.off, M a = 0)
    {b : Block (Fin n)} (hb : b ∈ u.table.blocks) :
    ∀ x ∈ b.full, ∀ y ∈ b.full, M (x,y) = 0 := by
  have solve := (u.valid.law b hb).solve
  intro x hx y hy
  apply solve _ (h.col y) _ x hx
  intro a ha
  change M (a,y) = 0
  rw [h.sym]
  apply solve _ (h.col a) _ y hy
  intro w hw
  by_cases he : w = a
  · subst w
    exact h.diag _
  rcases Table.off_mem hb hw ha he with hw' | hw'
  · exact hz _ hw'
  exact (h.sym _ _).trans (hz _ hw')

/-- Only strictly off-diagonal free pairs of the final blocks are needed. -/
theorem terminal (u : Stage C) : 8*u.r.length ≤ n^2 := by
  obtain ⟨s,M,_,hs,hl,hm,hz⟩ := u.clear u.table.off
  have empty : s = [] := by
    apply Classical.byContradiction
    intro h
    obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (List.length_pos_iff.mpr h)
    obtain ⟨hc,hf⟩ := (hm i hi).1
    obtain ⟨b,hb,hx⟩ := u.valid.cover (ends (C i)).1
    have he := u.inside _ (hs hi) _ (u.valid.isolate hb)
    have hy : (ends (C i)).2 ∈ b.full := by simpa [hx] using he
    exact hf (empty_block (u:=u) hc (hz _ hi) hb _ hx _ hy)
  rw [empty,List.length_nil] at hl
  have := Table.off_count u.valid
  omega

end Stage
end Erasure

#print axioms Erasure.Stage.install
#print axioms Erasure.Stage.terminal
