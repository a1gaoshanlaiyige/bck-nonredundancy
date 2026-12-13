import SingleStep

/-!
# Chronological trace bound with a variable target product

This is the moving-core argument with exact balancing. The deletion
step reuses Chronology.prune: at threshold d the charge is d per
lost label. Future witnesses are only required to pass *earlier*
tests. In particular there is no simultaneous global flow assumption.
-/

namespace P1.Rigid
open P1.Trace P1.Dynamic P1.Spread P1.Chronology
variable {A I : Type} {t : Nat}

def Before (c : Eight A) (z : A × A) (M : A × A → Rat) := Tight c M ∧ M z = 0
def Here (c : Eight A) (z : A × A) (M : A × A → Rat) := Tight c M ∧ M z = 1
def Fit (c : I → Eight A) (p : I → A × A) (r : List I) :=
  ∀ i ∈ r, (p i).1 ∈ slots (c i) ∧ (p i).2 ∈ slots (c i)

/-- A family retained from the future passes every current test.
    During insertion the latest test itself can still have value one. -/
def Pool (c : I → Eight A) (p : I → A × A) (r s : List I) (M : A × A → Rat) :=
  (∀ i ∈ r, Tight (c i) M) ∧ (∀ i ∈ s, M (p i) = 0)

theorem closed_pool (c : I → Eight A) (p : I → A × A) (r s : List I) : Closed (Pool c p r s) := by
  refine ⟨⟨fun i _ => (closed_tight _).1,fun i _ => rfl⟩,?_⟩
  rintro f g k ⟨hf,hf'⟩ ⟨hg,hg'⟩
  exact ⟨fun i hi => (closed_tight _).2 _ _ _ (hf i hi) (hg i hi),fun i hi => by
    simp only [axpy,hf' i hi,hg' i hi,Rat.mul_zero,Rat.add_zero]⟩

def Active (l : List A) (z : A × A) := z ∈ cart l l

private theorem insert {c : Fin t → Eight A} {p : Fin t → A × A} {l : List A} {r b : List (Fin t)}
    {V : Fin t → A × A → Rat}
    (h : Tri (fun i => Before (c i) (p i)) (fun i => Here (c i) (p i)) r V)
    (fit : Fit c p r) (hr : r.Nodup) (hc : Covers c l r)
    (hf : Frame (Pool c p r r) (Active l) b)
    (i : Fin t) (hi : i ∈ r) (hmax : ∀ j ∈ r, j ≤ i) :
    Frame (Pool c p r (r.erase i)) (Active l) (i::b) := by
  have hsub : r.erase i ⊆ r := fun _ h => List.mem_of_mem_erase h
  have h' : Frame (Without (Pool c p r (r.erase i)) (p i)) (Active l) b :=
    hf.relax (fun _ f => ⟨⟨f.1,fun _ e => f.2 _ (hsub e)⟩,f.2 i hi⟩) (fun _ e => e)
  have hi' : Active l (p i) := (cart_mem _ _ _ _).mpr
    ⟨hc i hi _ (fit i hi).1,hc i hi _ (fit i hi).2⟩
  apply h'.add (closed_pool _ _ _ _) hi' (V i)
  · constructor
    · intro j hj
      by_cases e : i=j
      · subst j; exact (h i hi).1.1
      · have := hmax j hj
        exact ((h i hi).2 j hj (by omega)).1
    · intro j hj
      have he := hmax j (hsub hj)
      have hne : j ≠ i := by
        intro e
        subst j
        exact hr.not_mem_erase hj
      exact ((h i hi).2 j (hsub hj) (by omega)).2
  · rw [(h i hi).1.2]; decide

/-- On entry the rows indexed by b are late directions still independent
    on l × l. On exit we have paid for all earlier tests and all of b.
    Removing a test can trigger a cascade of degree deletions, but their
    cost is charged only to the labels removed in that cascade. -/
theorem chain {d : Nat}
    (c : Fin t → Eight A) (p : Fin t → A × A) (V : Fin t → A × A → Rat)
    {tag : A → Bool}
    (l : List A) (r b : List (Fin t)) (hl : l.Nodup) (hr : r.Nodup)
    (hb : b.Nodup) (hne : ∀ i ∈ r, i ∉ b)
    (hc : Covers c l r) (hu : Distinct c r)
    (fit : Fit c p r) (hrole : ∀ i ∈ r, Roles tag (c i)) (hd : ∀ a ∈ l, d ≤ degree c r a)
    (h : Tri (fun i => Before (c i) (p i)) (fun i => Here (c i) (p i)) r V)
    (hf : Frame (Pool c p r r) (Active l) b) :
    (d*d) * (r.length + b.length) ≤
      (d*d) * (l.length*d) +
      (cart l l).length*1296 := by
  let D := d*d
  let C := 1296
  have heval : ∀ s M, Pool c p r s M → ∀ a ∈ cart l l,
      (D:Rat) * (M a * M a) ≤ (C:Rat) * dot (cart l l) M M :=
    fun _ _ h => double hr hc hu hrole h.1 hd
  by_cases he : ∃ i ∈ r, True
  · obtain ⟨i,hi,_,hm⟩ := last r (fun _ => True) he
    let r' := r.erase i
    have hn : (i::b).Nodup := List.nodup_cons.mpr ⟨hne i hi,hb⟩
    have hsub : r' ⊆ r := fun _ h => List.mem_of_mem_erase h
    obtain ⟨L,R,hL,hR,hS,hLL,hcount,hcover,hdeg⟩ :=
      prune c d l r' hl (hr.erase _)
        (fun _ hj => hc _ (hsub hj))
    have hprev : R ⊆ r := fun _ hj => hsub (hS _ hj)
    have hmem := insert h fit hr hc hf i hi (fun j e => hm j e trivial)
    obtain ⟨B,hB,hBS,hF,htrace⟩ :=
      Frame.restrict (closed_pool c p r r') (cart l l) (cart L L)
        (cart_sublist hLL hLL) hn hmem D C (heval r')
    have hnew : Frame (Pool c p R R) (Active L) B :=
      hF.relax (fun _ f => ⟨fun _ e => f.1 _ (hprev e),
        fun _ e => f.2 _ (hS _ e)⟩) (fun _ e => e)
    have hsep : ∀ j ∈ R, j ∉ B := by
      intro j hj he
      rcases List.mem_cons.mp (hBS he) with e | e
      · subst j
        exact hr.not_mem_erase (hS _ hj)
      · exact hne _ (hprev hj) e
    have hpred : Tri (fun i => Before (c i) (p i)) (fun i => Here (c i) (p i)) R V :=
      fun j hj => ⟨(h j (hprev hj)).1,fun _ e => (h j (hprev hj)).2 _ (hprev e)⟩
    have usub : Distinct c R :=
      fun j hj m hem => hu j (hprev hj) m (hprev hem)
    have hr' : r'.length + 1 = r.length := by
      unfold r'
      rw [List.length_erase_of_mem hi]
      have := List.length_pos_of_mem hi
      omega
    have ih := chain c p V L R B hL hR hB hsep hcover usub
      (fun i hi => fit i (hprev hi)) (fun i hi => hrole i (hprev hi)) hdeg hpred hnew
    have hrow := Nat.mul_le_mul_left D hcount
    have hs : D*r'.length + D = D*r.length := by
      rw [←Nat.mul_succ,Nat.succ_eq_add_one,hr']
    rw [List.length_cons,Nat.mul_succ] at htrace
    rw [Nat.mul_add,Nat.mul_add] at hrow
    rw [Nat.mul_add] at ih ⊢
    unfold D C at *
    omega
  · have er : r.length = 0 := by
      by_cases hp : 0 < r.length
      · exact False.elim (he ⟨_,r.get_mem ⟨0,hp⟩,trivial⟩)
      · omega
    obtain ⟨F,P,hm,hf⟩ := hf
    have ht := leverage (closed_pool c p r r) P (cart l l) b hb F
      (fun i hi => (hf i hi).1) hm (fun i hi => (hf i hi).2) D C (heval r)
    rw [er,Nat.zero_add]
    exact Nat.le_trans ht (Nat.le_add_left _ _)
termination_by r.length
decreasing_by
  have ham := disjoint_charge R r' Eq hR (fun j hj => ⟨j,hS _ hj,rfl⟩)
    (fun _ _ _ _ _ e e' => e.trans e'.symm)
  omega

theorem packed {d : Nat}
    (c : Fin t → Eight A) (p : Fin t → A × A) (V : Fin t → A × A → Rat)
    {tag : A → Bool}
    (l : List A) (r : List (Fin t)) (hl : l.Nodup) (hr : r.Nodup)
    (hc : Covers c l r) (hu : Distinct c r)
    (fit : Fit c p r) (hrole : ∀ i ∈ r, Roles tag (c i))
    (h : Tri (fun i => Before (c i) (p i)) (fun i => Here (c i) (p i)) r V) :
    (d*d) * r.length ≤ (d*d) * (l.length*d) + (l.length*l.length)*1296 := by
  obtain ⟨L,R,hL,hR,hs,hLL,hcost,hcover,hdeg⟩ :=
    prune c d l r hl hr hc
  have ht : Tri (fun i => Before (c i) (p i)) (fun i => Here (c i) (p i)) R V :=
    fun j hj => ⟨(h j (hs j hj)).1,fun i e => (h j (hs j hj)).2 i (hs i e)⟩
  have hu' : Distinct c R := fun i hi j hj => hu i (hs i hi) j (hs j hj)
  have hf : Frame (Pool c p R R) (Active L) ([] : List (Fin t)) :=
    ⟨V,fun i => p i,by simp [Minor],by simp⟩
  have hi := chain c p V L R [] hL hR (by simp) (by simp) hcover hu'
    (fun i hi => fit i (hs i hi)) (fun i hi => hrole i (hs i hi)) hdeg ht hf
  rw [List.length_nil,Nat.add_zero,cart_length] at hi
  have h₁ := Nat.mul_le_mul_left (d*d) hcost
  rw [Nat.mul_add,Nat.mul_add] at h₁
  have h₂ := Nat.mul_le_mul_right 1296 (Nat.mul_le_mul hLL.length_le hLL.length_le)
  omega

end P1.Rigid

#print axioms P1.Rigid.packed
