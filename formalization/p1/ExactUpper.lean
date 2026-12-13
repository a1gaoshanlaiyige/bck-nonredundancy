import ExactJoins

/-!
# An exact finite upper bound for ordered erasures

The charge of n+1 covers all linear failures and the diagonal together.
Every other test is charged to a permanent coordinate of an anchored
rectangle. The price of such coordinates never exceeds the number of
pairs from floor((n−1)/2) objects. At n ≤ 2 we count the possible
witnesses after a single test directly.
-/

namespace Erasure
open Forest Anchor P1.Trace P1.Dynamic
open P1 (Eight)

variable {n t : Nat} {C : Fin t → Eight (Fin n)} {s : List (Fin t)}

namespace Anchor

private theorem install {u : Table (Fin n)} {i : Fin t}
    (hu : Budget (prefixSpace C i) u) (live : ∃ f, prefixSpace C i f ∧ ∀ x, f x ≠ 0) :
    ∃ v, Budget (prefixSpace C i) v ∧ Grow u v ∧
      ∀ M, Channel (prefixSpace C i) M → ZeroOn M v.saved → M (ends (C i)) = 0 := by
  obtain ⟨x,a,s,b,y,r,w,z,hc⟩ :
      ∃ x a s b y r w z, C i = (x,a,s,b,y,r,w,z) := by
    rcases C i with ⟨x,a,s,b,y,r,w,z⟩
    exact ⟨_,_,_,_,_,_,_,_,rfl⟩
  have laws (f) (h : prefixSpace C i f) :
      f x + f a + f s = 0 ∧ f b + f y + f r = 0 ∧
      f x + f b + f w = 0 ∧ f a + f y + f z = 0 := by
    have e := h i (Fin.le_refl _)
    rw [hc] at e
    exact e
  obtain ⟨f,hf,hfn⟩ := live
  have e₁ : Line (prefixSpace C i) x a s :=
    ⟨fun g hg => (laws g hg).1,f,hf,hfn _,hfn _,hfn _⟩
  have e₂ : Line (prefixSpace C i) x b w :=
    ⟨fun g hg => (laws g hg).2.2.1,f,hf,hfn _,hfn _,hfn _⟩
  have e₃ : Line (prefixSpace C i) b y r :=
    ⟨fun g hg => (laws g hg).2.1,f,hf,hfn _,hfn _,hfn _⟩
  have hw := prefix_closed C i
  obtain ⟨b₀,hb₀,hx⟩ := hu.cover x
  obtain ⟨u₁,h₁,g₁,b₁,hb₁,v₁,_,hs⟩ := connect hw hu hb₀ hx e₁
  obtain ⟨u₂,h₂,g₂,b₂,hb₂,v₂,hb,_⟩ := connect hw h₁ hb₁ (v₁ hx) e₂
  obtain ⟨u₃,h₃,g₃,b₃,hb₃,v₃,_,hr⟩ := connect hw h₂ hb₂ hb e₃
  refine ⟨u₃,h₃,(g₁.trans g₂).trans g₃,?_⟩
  intro M hm hz
  rw [hc]
  exact h₃.solve _ hm hz b₃ hb₃ _ (v₃ (v₂ hs)) _ hr

private theorem process {s : List (Fin t)} (h : Prepared C s) :
    ∃ W u, Budget W u ∧
      (∀ i, (∀ j ∈ s, j ≤ i) → ∀ f, prefixSpace C i f → W f) ∧
      ∀ i ∈ s, ∀ M, Channel (prefixSpace C i) M → ZeroOn M u.saved →
        M (ends (C i)) = 0 := by
  by_cases hnil : s = []
  · refine ⟨fun _ => True,_,Budget.start _,fun _ _ _ _ => trivial,?_⟩
    simp [hnil]
  have hpos := List.length_pos_iff.mpr hnil
  obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos hpos
  obtain ⟨i,hi,_,maxi⟩ := last s (fun _ => True) ⟨a,ha,trivial⟩
  have hsm := List.length_erase_of_mem hi
  have sub : s.erase i ⊆ s := List.erase_subset
  have h' : Prepared C (s.erase i) := by
    refine ⟨h.nd.erase _,fun j hj => h.rows j (sub hj),?_⟩
    intro j hj
    obtain ⟨M,hM,hf,hg⟩ := h.hit j (sub hj)
    exact ⟨M,hM,hf,fun _ hk he => hg _ (sub hk) he⟩
  obtain ⟨W,u,hu,hk,hold⟩ := process h'
  have hn := hk i (fun j hj => maxi j (sub hj) trivial)
  obtain ⟨v,hv,g,hnew⟩ := install (hu.narrow hn) (h.rows i hi)
  refine ⟨_,v,hv,?_,?_⟩
  · intro j h f hf k hk
    have := h i hi
    exact hf _ (by omega)
  intro j hj M hm hz
  by_cases he : j = i
  · subst j; exact hnew _ hm hz
  exact hold _ ((List.mem_erase_of_ne he).mpr hj) M hm (fun _ h => hz _ (g.saved h))
termination_by s.length
decreasing_by omega

theorem residual_bound (h : Prepared C s) : s.length ≤ price n := by
  obtain ⟨_,u,hu,_,h₀⟩ := process h
  have all (i : Fin t) : ∃ M, i ∈ s →
      Fail (prefixSpace C i) C i M ∧ ∀ j ∈ s, j < i → OK (prefixSpace C j) C j M := by
    by_cases hi : i ∈ s
    · obtain ⟨M,hm,hf,hk⟩ := h.hit i hi
      refine ⟨M,fun _ => ⟨⟨hm,hf⟩,fun j hj hji => ⟨⟨hm.sym,hm.diag,?_⟩,hk j hj hji⟩⟩⟩
      exact fun x k hk => hm.col x k (by omega)
    exact ⟨fun _ => 0,fun g => False.elim (hi g)⟩
  let pass := fun i => OK (prefixSpace C i) C i
  let hit := fun i => Fail (prefixSpace C i) C i
  have ht : Tri pass hit s (fun i => Classical.choose (all i)) :=
    fun i => Classical.choose_spec (all i)
  have closed (i) : Closed (pass i) := by
    have hc := channel_closed (prefix_closed C i)
    refine ⟨⟨hc.1,rfl⟩,?_⟩
    intro f g k hf hg
    refine ⟨hc.2 _ _ _ hf.1 hg.1,?_⟩
    simp only [axpy,hf.2,hg.2,Rat.mul_zero,Rat.add_zero]
  have stable (i f g k) (hf : hit i f) (hg : pass i g) : hit i (axpy f g k) := by
    refine ⟨(channel_closed (prefix_closed C i)).2 _ _ _ hf.1 hg.1,?_⟩
    simpa only [axpy,hg.2,Rat.mul_zero,Rat.add_zero] using hf.2
  obtain ⟨r,F,_,hs,hl,hh,hz⟩ := clear_tri pass hit closed stable s h.nd _ ht u.saved
  have empty : r = [] := by
    apply Classical.byContradiction
    intro hr
    obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (List.length_pos_iff.mpr hr)
    have bad := (hh i hi).1
    exact bad.2 (h₀ _ (hs hi) _ bad.1 (hz _ hi))
  rw [empty,List.length_nil] at hl
  have := hu.total
  omega

end Anchor

theorem Chain.quota {m : Fin t → Mode} (h : Chain n t m) : t ≤ n + 1 + price n := by
  obtain ⟨C,σ,_,hbad,hgood⟩ := h.toQ
  obtain ⟨s,hs,hp⟩ := Preclear.prepare hbad hgood
  have := residual_bound hp
  omega

private theorem one3 (a b c : Bool) (h : code a + code b + code c = 0) :
    a.toNat + b.toNat + c.toNat = 1 := by
  cases a <;> cases b <;> cases c <;> simp [code] at * <;> grind

private def get2 (a b : Bool) (i : Fin 2) := if i = 0 then a else b

private def rule (x y z : Fin 2) (a b : Bool) :=
  (get2 a b x).toNat + (get2 a b y).toNat + (get2 a b z).toNat = 1

set_option synthInstance.maxSize 2048 in
private theorem only_two : ∀ (x y z : Fin 2) (a b c d : Bool),
    rule x y z a b → rule x y z c d → a = c ∧ b = d := by
  unfold rule
  decide

private theorem unique (c : Eight (Fin 2)) (σ τ : Fin 2 → Bool)
    (h : P1.Q (P1.evaluate σ c)) (g : P1.Q (P1.evaluate τ c)) : σ = τ := by
  rcases c with ⟨x,y,z,a,b,s,p,q⟩
  have read (σ : Fin 2 → Bool) (x : Fin 2) : get2 (σ 0) (σ 1) x = σ x := by
    by_cases hx : x = 0
    · subst x; rfl
    have : x = 1 := by omega
    subst x; rfl
  have unit (f : Fin 2 → Bool) (hf : P1.Q (P1.evaluate f (x,y,z,a,b,s,p,q))) :
      rule x y z (f 0) (f 1) := by
    simp only [rule,read]
    exact one3 _ _ _ (((test_iff _ _).mp hf).1.1)
  obtain ⟨e₀,e₁⟩ := only_two x y z _ _ _ _ (unit σ h) (unit τ g)
  funext i
  rw [← read σ i,← read τ i,e₀,e₁]

theorem Chain.two {m : Fin t → Mode} (h : Chain 2 t m) : t ≤ 2 := by
  obtain ⟨c,σ,_,hbad,hgood⟩ := h.toQ
  apply Classical.byContradiction
  intro hn
  let i : Fin t := ⟨0,by omega⟩
  let j : Fin t := ⟨1,by omega⟩
  let k : Fin t := ⟨2,by omega⟩
  have e := unique (c i) (σ j) (σ k)
    (hgood j i (by show 0 < 1; decide)) (hgood k i (by show 0 < 2; decide))
  apply hbad j
  rw [e]
  exact hgood k j (by show 1 < 2; decide)

/-- The extremal *ordered* length; ordinary private families are a
    special case for the upper bound only. -/
def maximum (n : Nat) := if n < 3 then n else n + 1 + price n

theorem Chain.exact_upper {m : Fin t → Mode} (h : Chain n t m) : t ≤ maximum n := by
  unfold maximum
  split
  · rename_i hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl|rfl|rfl
    · exact h.upper
    · exact h.upper
    exact h.two
  exact h.quota

end Erasure

#print axioms Erasure.Anchor.residual_bound
#print axioms Erasure.Chain.quota
#print axioms Erasure.Chain.exact_upper
