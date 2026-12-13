import AnchorPairs

/-!
# Permanent slots at exact cost

The sum of prices over current blocks pays for every slot used since
the start, including ones in superseded blocks. No extension of an old
matrix to future equations is needed. A genuine three-block merge has
one more unit of effective width than the sum of the three guaranteed
old widths; its cost is the increment of the pair count.
-/

namespace Erasure.Anchor

open Forest P1.Trace

variable {n : Nat} {W V : (Fin n → Rat) → Prop} {M : Ready.Mat n}
         {a b c : Block (Fin n)} {x y z : Fin n}
         {u v w : Table (Fin n)}

def pool : List (Block (Fin n)) → Nat
  | [] => 0
  | a :: l => price a.mass + pool l

theorem pool_perm {l r : List (Block (Fin n))} (h : l.Perm r) : pool l = pool r := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [pool,ih]
  | swap => simp only [pool]; omega
  | trans _ _ hx hy => exact hx.trans hy

theorem pool_append (l r : List (Block (Fin n))) : pool (l++r) = pool l + pool r := by
  induction l with
  | nil => simp [pool]
  | cons a l ih => simp only [List.cons_append,pool,ih,Nat.add_assoc]

theorem pool_bound (l : List (Block (Fin n))) : pool l ≤ price (mass l) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [pool,mass]
    have := price_add a.mass (mass l)
    omega

structure Budget (W : (Fin n → Rat) → Prop) (u : Table (Fin n)) : Prop where
  size : mass u.blocks = n
  paid : u.saved.length ≤ pool u.blocks
  cover : ∀ x, ∃ a ∈ u.blocks, x ∈ a.full
  good : ∀ a ∈ u.blocks, Good W a
  solve : ∀ M, Channel W M → ZeroOn M u.saved → ∀ a ∈ u.blocks, Rect M a.full a.full

theorem Budget.total (h : Budget W u) : u.saved.length ≤ price n := by
  have := pool_bound u.blocks
  rw [h.size] at this
  exact Nat.le_trans h.paid this

theorem Budget.start (W : (Fin n → Rat) → Prop) : Budget W (Table.start n) := by
  have hu := Table.start_valid (n:=n) (W:=W)
  refine ⟨hu.size,Nat.zero_le _,hu.cover,?_,?_⟩
  · intro a ha
    refine ⟨hu.law _ ha,?_⟩
    obtain ⟨x,_,e⟩ := List.mem_map.mp ha
    subst a
    exact fun _ h => h
  intro M hm _ a ha
  obtain ⟨x,_,e⟩ := List.mem_map.mp ha
  subst a
  simpa [Rect] using hm.diag x

theorem Budget.narrow (h : Budget W u) (k : ∀ f, V f → W f) : Budget V u :=
  ⟨h.size,h.paid,h.cover,fun b hb => ⟨(h.good b hb).law.narrow k,(h.good b hb).sub⟩,
    fun _ hm => h.solve _ ⟨hm.sym,hm.diag,fun x => k _ (hm.col x)⟩⟩

structure Grow (u v : Table (Fin n)) : Prop where
  blocks : ∀ a ∈ u.blocks, ∃ b ∈ v.blocks, a.full ⊆ b.full
  saved : u.saved ⊆ v.saved

theorem Grow.refl (u : Table (Fin n)) : Grow u u :=
  ⟨fun a ha => ⟨a,ha,fun _ h => h⟩,fun _ h => h⟩

theorem Grow.trans (e : Grow u v) (f : Grow v w) : Grow u w := by
  refine ⟨?_,e.saved.trans f.saved⟩
  intro a ha
  obtain ⟨b,hb,ab⟩ := e.blocks _ ha
  obtain ⟨c,hc,bc⟩ := f.blocks _ hb
  exact ⟨c,hc,ab.trans bc⟩

def Fuse (W : (Fin n → Rat) → Prop) (u : Table (Fin n)) (r : List (Block (Fin n))) :=
  ∃ v, Budget W v ∧ Grow u v ∧ ∃ d ∈ v.blocks, ∀ b ∈ r, b.full ⊆ d.full

theorem Fuse.sub {r s : List (Block (Fin n))} (h : Fuse W u r) (hs : s ⊆ r) : Fuse W u s := by
  obtain ⟨v,hv,hs',d,hd,hk⟩ := h
  exact ⟨v,hv,hs',d,hd,fun _ h' => hk _ (hs h')⟩

private theorem replace (hu : Budget W u) {r l : List (Block (Fin n))}
    (hl : u.blocks.Perm (r++l))
    (d : Block (Fin n)) (hd : Good W d) (md : d.mass = mass r)
    (sub : ∀ b ∈ r, b.full ⊆ d.full)
    (paid : List (Fin n × Fin n))
    (cost : pool r + paid.length ≤ price d.mass)
    (zero : ∀ M, Channel W M → ZeroOn M paid →
      (∀ b ∈ r, Rect M b.full b.full) → Rect M d.full d.full) :
    Fuse W u r := by
  let v : Table (Fin n) := ⟨d::l,u.saved++paid⟩
  have hd' : d ∈ v.blocks := List.mem_cons_self
  have left : ∀ b ∈ r, b ∈ u.blocks :=
    fun b hb => hl.mem_iff.mpr ((List.subset_append_left _ _) hb)
  have right : ∀ b ∈ l, b ∈ u.blocks :=
    fun b hb => hl.mem_iff.mpr ((List.subset_append_right _ _) hb)
  have grow : Grow u v := by
    refine ⟨?_,List.subset_append_left _ _⟩
    intro a ha
    rcases List.mem_append.mp (hl.mem_iff.mp ha) with h|h
    · exact ⟨d,hd',sub _ h⟩
    exact ⟨a,List.mem_cons_of_mem _ h,fun _ h => h⟩
  refine ⟨v,?_,grow,d,hd',sub⟩
  constructor
  · refine Eq.trans ?_ hu.size
    rw [mass_perm hl,mass_append]
    exact congrArg (fun a => a + mass l) md
  · have := hu.paid
    rw [pool_perm hl,pool_append] at this
    simp only [v,List.length_append,pool]
    omega
  · intro a
    obtain ⟨b,hb,hx⟩ := hu.cover a
    obtain ⟨c,hc,hg⟩ := grow.blocks b hb
    exact ⟨c,hc,hg hx⟩
  · intro a ha
    rcases List.mem_cons.mp ha with eq|h
    · subst a; exact hd
    exact hu.good _ (right _ h)
  intro M hm hz a ha
  obtain ⟨hold,hnew⟩ := zero_cat hz
  have he := hu.solve M hm hold
  rcases List.mem_cons.mp ha with eq|h
  · subst a; exact zero M hm hnew (fun _ h => he _ (left _ h))
  exact he a (right _ h)

private theorem pair (hw : Closed W) (hu : Budget W u)
    (ha : a ∈ u.blocks) (hb : b ∈ u.blocks) (e : Line W x y z)
    (hx : x ∈ a.full) (hy : y ∈ b.full) (hz : z ∈ b.full) : Fuse W u [a,b] := by
  by_cases hba : b = a
  · subst b
    refine ⟨u,hu,Grow.refl _,a,ha,?_⟩
    intro c hc
    have : c = a := by simpa using hc
    subst c; exact fun _ h => h
  classical
  have hl := (List.perm_cons_erase ha).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne hba).mpr hb)).cons a)
  obtain ⟨f,hf,hfx,_,_⟩ := e.live
  obtain ⟨r,hr,hr'⟩ := arm_at hw (hu.good a ha) hx ⟨f,hf,hfx⟩
  obtain ⟨s,hs,hs'⟩ := arm hw (hu.good b hb)
    (fun f hf hz' => by simpa only [hz' _ hy,hz' _ hz,Rat.add_zero] using e.sum f hf)
    ⟨f,hf,hfx⟩
  let d : Block (Fin n) := ⟨a.full++b.full,x::(r++s)⟩
  have hlen := Nat.le_trans (Nat.add_le_add hr' hs') (width_add a.mass b.mass)
  have hd : Good W d := join_good hr hs hx hlen
  have md : d.mass = a.mass+b.mass := List.length_append
  refine replace hu (r:=[a,b]) (l:=((u.blocks.erase a).erase b)) hl d hd
    (by simpa [mass] using md) ?_ (box r s) ?_ ?_
  · intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl
    · exact List.subset_append_left _ _
    exact List.subset_append_right _ _
  · simp only [pool,md,box_size]
    have := Nat.mul_le_mul hr' hs'
    have := price_add a.mass b.mass
    omega
  intro M hm hzero hold
  exact join_zero hr hs hm (hold _ (by simp : a ∈ _)) (hold _ (by simp : b ∈ _)) hzero

private theorem three_price {a b c p q r : Nat}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : p ≤ width a) (hq : q ≤ width b) (hr : r ≤ width c) :
    price a + price b + price c + (q*r + q + r + p*(q+r+1)) ≤ price (a+(b+c)) := by
  have ht : width a+(width b+width c+1) ≤ width (a+(b+c)) := by unfold width; omega
  have h₁ := bin_mono ht
  rw [bin_add,bin_add,bin_add] at h₁
  have h₂ := Nat.mul_le_mul hq hr
  have h₃ := Nat.mul_le_mul hp (Nat.add_le_add_right (Nat.add_le_add hq hr) 1)
  have h₄ : bin 1 = 0 := rfl
  unfold price
  omega

private theorem triple (hw : Closed W) (hu : Budget W u)
    (ha : a ∈ u.blocks) (hb : b ∈ u.blocks) (hc : c ∈ u.blocks)
    (hba : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b)
    (e : Line W x y z)
    (hx : x ∈ a.full) (hy : y ∈ b.full) (hz : z ∈ c.full) : Fuse W u [a,b,c] := by
  classical
  have hb' := (List.mem_erase_of_ne hba).mpr hb
  have hc' := (List.mem_erase_of_ne hcb).mpr ((List.mem_erase_of_ne hca).mpr hc)
  have hl := (List.perm_cons_erase ha).trans
    (((List.perm_cons_erase hb').trans ((List.perm_cons_erase hc').cons b)).cons a)
  obtain ⟨f,hf,hfx,hfy,hfz⟩ := e.live
  obtain ⟨r,hr,hr'⟩ := arm_at hw (hu.good a ha) hx ⟨f,hf,hfx⟩
  obtain ⟨s,hs,hs'⟩ := arm_at hw (hu.good b hb) hy ⟨f,hf,hfy⟩
  obtain ⟨t,ht,ht'⟩ := arm_at hw (hu.good c hc) hz ⟨f,hf,hfz⟩
  have he := pair_arm hs ht e hy
  have ap := (hu.good _ ha).law.pos
  have bp := (hu.good _ hb).law.pos
  have cp := (hu.good _ hc).law.pos
  have hlen : r.length + (y::(s++t)).length ≤ width (a.mass + (b.full++c.full).length) := by
    simp only [List.length_cons,List.length_append]
    unfold width Block.mass at *
    omega
  let d : Block (Fin n) := ⟨a.full++(b.full++c.full),x::(r++(y::(s++t)))⟩
  have hd : Good W d := join_good hr he hx hlen
  have md : d.mass = a.mass+(b.mass+c.mass) := by simp [Block.mass,d]
  refine replace hu (r:=[a,b,c]) (l:=(((u.blocks.erase a).erase b).erase c)) hl d hd
    (by simpa [mass] using md) ?_ (cornerBox y z s t ++ box r (y::(s++t))) ?_ ?_
  · intro g hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl
    · exact List.subset_append_left _ _
    · exact (List.subset_append_left _ _).trans (List.subset_append_right _ _)
    exact (List.subset_append_right _ _).trans (List.subset_append_right _ _)
  · simp only [pool,md,List.length_append,corner_size,box_size,List.length_cons]
    have := three_price ap bp cp hr' hs' ht'
    omega
  intro M hm hzero hold
  obtain ⟨h₁,h₂⟩ := zero_cat hzero
  exact join_zero hr he hm (hold a (by simp))
    (corner_zero hs ht hm e (hold b (by simp)) (hold c (by simp)) h₁) h₂

/-- A triple may use repeated labels or hit just one or two old blocks.
    In particular no general-position hypotheses occur here. -/
theorem connect (hw : Closed W) (hu : Budget W u)
    (ha : a ∈ u.blocks) (hx : x ∈ a.full) (e : Line W x y z) :
    ∃ v, Budget W v ∧ Grow u v ∧
      ∃ d ∈ v.blocks, a.full ⊆ d.full ∧ y ∈ d.full ∧ z ∈ d.full := by
  obtain ⟨b,hb,hy⟩ := hu.cover y
  obtain ⟨c,hc,hz⟩ := hu.cover z
  have goal : Fuse W u [a,b,c] := by
    by_cases hba : b = a
    · subst b
      exact (pair hw hu hc ha e.rev hz hy hx).sub
        (by intro e he; simp at he ⊢; grind)
    by_cases hca : c = a
    · subst c
      exact (pair hw hu hb ha e.swap hy hx hz).sub
        (by intro e he; simp at he ⊢; grind)
    by_cases hcb : c = b
    · subst c
      exact (pair hw hu ha hb e hx hy hz).sub
        (by intro e he; simp at he ⊢; grind)
    exact triple hw hu ha hb hc hba hca hcb e hx hy hz
  obtain ⟨v,hv,hs,d,hd,hk⟩ := goal
  exact ⟨v,hv,hs,d,hd,hk a (by simp),hk b (by simp) hy,hk c (by simp) hz⟩

end Erasure.Anchor

#print axioms Erasure.Anchor.connect
#print axioms Erasure.Anchor.Budget.total
