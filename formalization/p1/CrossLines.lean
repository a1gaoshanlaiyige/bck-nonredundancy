import ForestLedger

/-!
# Adding a relation to the ledger

At the current stage all three labels of a link sum to zero throughout
the current space, and some current solution is nonzero at all three.
Consequently the value at a singleton side of the link gives a shared
nonzero functional. Labels may coincide; the counting argument only
distinguishes which blocks have to be combined.
-/

namespace Erasure.Forest
open P1.Trace

variable {A : Type} {W : (A → Rat) → Prop} {x y z : A}

structure Line (W : (A → Rat) → Prop) (x y z : A) : Prop where
  sum : ∀ f, W f → f x + f y + f z = 0
  live : ∃ f, W f ∧ f x ≠ 0 ∧ f y ≠ 0 ∧ f z ≠ 0

theorem Line.swap (h : Line W x y z) : Line W y x z := by
  obtain ⟨f,hf,hx,hy,hz⟩ := h.live
  refine ⟨?_,f,hf,hy,hx,hz⟩
  intro g hg
  rw [Rat.add_comm (g y),h.sum _ hg]

theorem Line.rev (h : Line W x y z) : Line W z y x := by
  obtain ⟨f,hf,hx,hy,hz⟩ := h.live
  refine ⟨?_,f,hf,hz,hy,hx⟩
  intro g hg
  have := h.sum g hg
  grind

def Line.left (h : Line W x y z) {b c : Block A}
    (hx : x ∈ b.full) (hy : y ∈ c.full) (hz : z ∈ c.full) : Link W b c where
  test f := f x
  add _ _ _ := rfl
  left _ _ h₁ := h₁ _ hx
  right f hf h₁ := by simpa only [h₁ _ hy,h₁ _ hz,Rat.add_zero] using h.sum f hf
  live := by
    obtain ⟨f,hf,he,_⟩ := h.live
    exact ⟨f,hf,he⟩

def Link.flip {b c : Block A} (e : Link W b c) : Link W c b :=
  ⟨e.test,e.add,e.right,e.left,e.live⟩

namespace Table

variable {u : Table A} {n : Nat} {a b c : Block A}

def Fuse (u : Table A) (n : Nat) (W : (A → Rat) → Prop) (r : List (Block A)) :=
  ∃ v, v.Valid n W ∧ u.Step v ∧
    ∃ d ∈ v.blocks, ∀ e ∈ r, e.full ⊆ d.full

private theorem Fuse.sub {r s : List (Block A)} (h : u.Fuse n W r)
    (hs : s ⊆ r) : u.Fuse n W s := by
  obtain ⟨v,hv,hs',d,hd,hk⟩ := h
  exact ⟨v,hv,hs',d,hd,fun _ h' => hk _ (hs h')⟩

private theorem pair (hw : Closed W) (hu : u.Valid n W)
    (ha : a ∈ u.blocks) (hb : b ∈ u.blocks) (hn : b ≠ a)
    (hle : a.mass ≤ b.mass) (link : Link W a b) : u.Fuse n W [a,b] := by
  classical
  have e := (List.perm_cons_erase ha).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne hn).mpr hb)).cons a)
  exact merge hw hu a [b] _ e (by simp) (by simpa [mass] using hle)
    ⟨link.test,link.add,link.left,fun f hf hz =>
      link.right f hf (fun _ h => hz _ ((pack_mem (r:=[b]) (b:=b) (by simp)).1 h)),
      link.live⟩

private theorem two (hw : Closed W) (hu : u.Valid n W)
    (ha : a ∈ u.blocks) (hb : b ∈ u.blocks) (h : Line W x y z)
    (hx : x ∈ a.full) (hy : y ∈ b.full) (hz : z ∈ b.full) : u.Fuse n W [a,b] := by
  by_cases he : b = a
  · subst b
    refine ⟨u,hu,Step.refl _,a,ha,?_⟩
    intro c hc
    have : c = a := by simpa using hc
    subst c; exact fun _ h => h
  by_cases ht : a.mass ≤ b.mass
  · exact pair hw hu ha hb he ht (h.left hx hy hz)
  exact (pair hw hu hb ha (Ne.symm he) (by omega) (h.left hx hy hz).flip).sub
    (by intro e he'; simp at he' ⊢; exact he'.symm)

private theorem triple (hw : Closed W) (hu : u.Valid n W)
    (ha : a ∈ u.blocks) (hb : b ∈ u.blocks) (hc : c ∈ u.blocks)
    (hba : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b)
    (hle : a.mass ≤ b.mass + c.mass) (h : Line W x y z)
    (hx : x ∈ a.full) (hy : y ∈ b.full) (hz : z ∈ c.full) :
    u.Fuse n W [a,b,c] := by
  classical
  have hb' := (List.mem_erase_of_ne hba).mpr hb
  have hc' := (List.mem_erase_of_ne hcb).mpr ((List.mem_erase_of_ne hca).mpr hc)
  have e := (List.perm_cons_erase ha).trans
    (((List.perm_cons_erase hb').trans ((List.perm_cons_erase hc').cons b)).cons a)
  exact merge hw hu a [b,c] _ e (by simp) (by simpa [mass] using hle)
    (h.left hx ((pack_mem (b:=b) (r:=[b,c]) (by simp)).1 hy)
      ((pack_mem (b:=c) (r:=[b,c]) (by simp)).1 hz))

/-- Extend the block containing x across a triple. -/
theorem connect (hw : Closed W) (hu : u.Valid n W)
    (ha : a ∈ u.blocks) (hx : x ∈ a.full) (h : Line W x y z) :
    ∃ v, v.Valid n W ∧ u.Step v ∧
      ∃ d ∈ v.blocks, a.full ⊆ d.full ∧ y ∈ d.full ∧ z ∈ d.full := by
  obtain ⟨b,hb,hy⟩ := hu.cover y
  obtain ⟨c,hc,hz⟩ := hu.cover z
  have goal : u.Fuse n W [a,b,c] := by
    by_cases hba : b = a
    · subst b
      exact (two hw hu hc ha h.rev hz hy hx).sub
        (by intro e he; simp at he ⊢; grind)
    by_cases hca : c = a
    · subst c
      exact (two hw hu hb ha h.swap hy hx hz).sub
        (by intro e he; simp at he ⊢; grind)
    by_cases hcb : c = b
    · subst c
      exact (two hw hu ha hb h hx hy hz).sub
        (by intro e he; simp at he ⊢; grind)
    by_cases hle : a.mass ≤ b.mass + c.mass
    · exact triple hw hu ha hb hc hba hca hcb hle h hx hy hz
    exact (triple hw hu hb ha hc (Ne.symm hba) hcb hca (by omega)
      h.swap hy hx hz).sub (by intro e he; simp at he ⊢; grind)
  obtain ⟨v,hv,hs,d,hd,hk⟩ := goal
  exact ⟨v,hv,hs,d,hd,hk a (by simp),hk b (by simp) hy,hk c (by simp) hz⟩

end Table
end Erasure.Forest

#print axioms Erasure.Forest.Table.connect
