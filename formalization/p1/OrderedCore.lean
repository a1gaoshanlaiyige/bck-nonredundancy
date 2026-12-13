import DynamicTrace
import LevelGrowth

/-!
# A moving minimum-degree core for ordered P₁

Tests are removed from latest to earliest. At an active stage we can
bring in the latest test's witness, since it respects every constraint
on that core. The surviving late witnesses have zero target products on
all earlier tests. Repeatedly peel low degrees to obtain the next core.

There are two separate ledgers: every label can be peeled only once,
and every ordered pair of labels can leave the core only once. The
second ledger pays for the dimensions lost under restriction.
-/

namespace P1.Chronology
open P1.Trace P1.Dynamic P1.Spread
variable {A I : Type} {t : Nat}

/-- The common linear constraints at all earlier tests. -/
def Earlier (c : Eight A) (M : A × A → Rat) :=
  Tensor c M ∧ Local c M ∧ M (key c) = 0

def Current (c : Eight A) (M : A × A → Rat) :=
  Tensor c M ∧ Local c M ∧ M (key c) = 1

theorem closed_earlier (c : Eight A) : Closed (Earlier c) := by
  refine ⟨⟨(closed_tensor c).1,(closed_local c).1,rfl⟩,?_⟩
  intro f g k hf hg
  exact ⟨(closed_tensor c).2 _ _ _ hf.1 hg.1,
    (closed_local c).2 _ _ _ hf.2.1 hg.2.1,
    by simp only [axpy,hf.2.2,hg.2.2,Rat.mul_zero,Rat.add_zero]⟩

theorem stable_current (c : Eight A) (f g : A × A → Rat) (k : Rat)
    (hf : Current c f) (hg : Earlier c g) : Current c (axpy f g k) :=
  ⟨(closed_tensor c).2 _ _ _ hf.1 hg.1,
    (closed_local c).2 _ _ _ hf.2.1 hg.2.1,
    by simp only [axpy,hf.2.2,hg.2.2,Rat.mul_zero,Rat.add_zero]⟩

theorem unique_pairs {c : Fin t → Eight A} {r : List (Fin t)}
    {V : Fin t → A × A → Rat}
    (h : Tri (fun i => Earlier (c i)) (fun i => Current (c i)) r V)
    (hz : ∀ i ∈ r, ∀ a, V i (a,a) = 0) : Unique c r := by
  have rule : ∀ i ∈ r, ∀ j ∈ r, j < i → ∀ z,
      z ∈ pairs (c i) → z ∈ pairs (c j) → False := by
    intro i hi j hj he z hf hg
    have a := (h i hi).1
    have b := (h i hi).2 j hj he
    have x := copies a.2.1 (hz i hi) z hf
    have y := copies b.2.1 (hz i hi) z hg
    rw [a.2.2] at x
    rw [b.2.2] at y
    grind
  intro i hi j hj z hf hg
  have : ¬i < j := fun e => rule j hj i hi e z hg hf
  have : ¬j < i := fun e => rule i hi j hj e z hf hg
  omega

open Classical in
private theorem count_partition (r : List I) (p : I → Prop) :
    (keep r fun i => ¬p i).length + (keep r p).length = r.length := by
  simpa [keep,Nat.add_comm] using
    (List.filter_append_perm (fun i => decide (p i)) r).length_eq

open Classical in
/-- A loss bound by the number of removed labels, rather than by the
    size of the original label set. This is needed after every test. -/
theorem prune (c : I → Eight A) (k : Nat)
    (l : List A) (r : List I) (hl : l.Nodup) (hr : r.Nodup)
    (hcover : Covers c l r) :
    ∃ L : List A, ∃ R : List I,
      L.Nodup ∧ R.Nodup ∧ (∀ i ∈ R, i ∈ r) ∧ L.Sublist l ∧
      r.length + L.length*k ≤ R.length + l.length*k ∧ Covers c L R ∧
      ∀ a ∈ L, k ≤ degree c R a := by
  by_cases h : ∃ a ∈ l, degree c r a < k
  · obtain ⟨a,ha,hd⟩ := h
    let t := keep r fun i => a ∉ slots (c i)
    have ht : t.Sublist r := List.filter_sublist
    have hh : Covers c (l.erase a) t := by
      intro i hi x hx
      have hn := (kept.mp hi).2
      have e : x ≠ a := fun eq => hn (eq ▸ hx)
      exact (List.mem_erase_of_ne e).mpr (hcover i (ht.subset hi) _ hx)
    have he : t.length + degree c r a = r.length := by
      exact count_partition r (fun i => a ∈ slots (c i))
    have hae : (l.erase a).length + 1 = l.length := by
      rw [List.length_erase_of_mem ha]
      have := List.length_pos_of_mem ha
      omega
    obtain ⟨L,R,hL,hR,hs,hL',hR',hz⟩ :=
      prune c k (l.erase a) t (hl.erase a) (hr.sublist ht) hh
    refine ⟨L,R,hL,hR,fun i hi => ht.subset (hs i hi),hL'.trans List.erase_sublist,?_,hz⟩
    rw [←hae,Nat.succ_mul]
    omega
  · exact ⟨l,r,hl,hr,fun _ hm=>hm,List.Sublist.refl _,by omega,hcover,
      fun a ha => Nat.le_of_not_lt fun he => h ⟨a,ha,he⟩⟩
termination_by l.length
decreasing_by omega

/-- A family retained from the future passes every current test.
    During insertion the latest test itself can still have value one. -/
def Pool (c : I → Eight A) (r s : List I) (M : A × A → Rat) :=
  (∀ i ∈ r, Tensor (c i) M) ∧ (∀ i ∈ s, M (key (c i)) = 0)

theorem closed_pool (c : I → Eight A) (r s : List I) : Closed (Pool c r s) := by
  refine ⟨⟨fun i _ => (closed_tensor _).1,fun i _ => rfl⟩,?_⟩
  rintro f g k ⟨hf,hf'⟩ ⟨hg,hg'⟩
  exact ⟨fun i hi => (closed_tensor _).2 _ _ _ (hf i hi) (hg i hi),fun i hi => by
    simp only [axpy,hf' i hi,hg' i hi,Rat.mul_zero,Rat.add_zero]⟩

def Active (l : List A) (z : A × A) := z ∈ cart l l

private theorem insert {c : Fin t → Eight A} {l : List A} {r b : List (Fin t)}
    {V : Fin t → A × A → Rat}
    (h : Tri (fun i => Earlier (c i)) (fun i => Current (c i)) r V)
    (hr : r.Nodup) (hc : Covers c l r)
    (hf : Frame (Pool c r r) (Active l) b)
    (i : Fin t) (hi : i ∈ r) (hmax : ∀ j ∈ r, j ≤ i) :
    Frame (Pool c r (r.erase i)) (Active l) (i::b) := by
  have hsub : r.erase i ⊆ r := fun _ h => List.mem_of_mem_erase h
  have h' : Frame (Without (Pool c r (r.erase i)) (key (c i))) (Active l) b :=
    hf.relax (fun _ f => ⟨⟨f.1,fun _ e => f.2 _ (hsub e)⟩,f.2 i hi⟩) (fun _ e => e)
  have hi' : Active l (key (c i)) := (cart_mem _ _ _ _).mpr
    ⟨hc i hi _ (key_mem (c i)).1,hc i hi _ (key_mem (c i)).2⟩
  apply h'.add (closed_pool _ _ _) hi' (V i)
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
      exact ((h i hi).2 j (hsub hj) (by omega)).2.2
  · rw [(h i hi).1.2.2]; decide

/-- On entry the rows indexed by b are late directions still independent
    on l × l. On exit we have paid for all earlier tests and all of b.
    Removing a test can trigger a cascade of degree deletions, but their
    cost is charged only to the labels removed in that cascade. -/
theorem chain {k d : Nat} (base : 2*d ≤ 2^(2^k))
    (c : Fin t → Eight A) (V : Fin t → A × A → Rat)
    (l : List A) (r b : List (Fin t)) (hl : l.Nodup) (hr : r.Nodup)
    (hb : b.Nodup) (hne : ∀ i ∈ r, i ∉ b)
    (hc : Covers c l r) (hu : Unique c r) (hd : ∀ a ∈ l, 8*(2*d) ≤ degree c r a)
    (h : Tri (fun i => Earlier (c i)) (fun i => Current (c i)) r V)
    (hf : Frame (Pool c r r) (Active l) b) :
    (d*d) * (r.length + b.length) ≤
      (d*d) * (l.length*(8*(2*d))) +
      (cart l l).length*((3^k*3^k)*(3^k*3^k)) := by
  let D := d*d
  let C := (3^k*3^k)*(3^k*3^k)
  have heval : ∀ s M, Pool c r s M → ∀ a ∈ cart l l,
      (D:Rat) * (M a * M a) ≤ (C:Rat) * dot (cart l l) M M :=
    fun _ _ h => double hl hr hc hu h.1 hd base
  by_cases he : ∃ i ∈ r, True
  · obtain ⟨i,hi,_,hm⟩ := last r (fun _ => True) he
    let r' := r.erase i
    have hn : (i::b).Nodup := List.nodup_cons.mpr ⟨hne i hi,hb⟩
    have hsub : r' ⊆ r := fun _ h => List.mem_of_mem_erase h
    obtain ⟨L,R,hL,hR,hS,hLL,hcount,hcover,hdeg⟩ :=
      prune c (8*(2*d)) l r' hl (hr.erase _)
        (fun _ hj => hc _ (hsub hj))
    have hprev : R ⊆ r := fun _ hj => hsub (hS _ hj)
    have hmem := insert h hr hc hf i hi (fun j e => hm j e trivial)
    obtain ⟨B,hB,hBS,hF,htrace⟩ :=
      Frame.restrict (closed_pool c r r') (cart l l) (cart L L)
        (cart_sublist hLL hLL) hn hmem D C (heval r')
    have hnew : Frame (Pool c R R) (Active L) B :=
      hF.relax (fun _ f => ⟨fun _ e => f.1 _ (hprev e),
        fun _ e => f.2 _ (hS _ e)⟩) (fun _ e => e)
    have hsep : ∀ j ∈ R, j ∉ B := by
      intro j hj he
      rcases List.mem_cons.mp (hBS he) with e | e
      · subst j
        exact hr.not_mem_erase (hS _ hj)
      · exact hne _ (hprev hj) e
    have hpred : Tri (fun i => Earlier (c i)) (fun i => Current (c i)) R V :=
      fun j hj => ⟨(h j (hprev hj)).1,fun _ e => (h j (hprev hj)).2 _ (hprev e)⟩
    have usub : Unique c R :=
      fun j hj m hem => hu j (hprev hj) m (hprev hem)
    have hr' : r'.length + 1 = r.length := by
      unfold r'
      rw [List.length_erase_of_mem hi]
      have := List.length_pos_of_mem hi
      omega
    have ih := chain base c V L R B hL hR hB hsep hcover usub hdeg hpred hnew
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
    obtain ⟨F,p,hm,hf⟩ := hf
    have ht := leverage (closed_pool c r r) p (cart l l) b hb F
      (fun i hi => (hf i hi).1) hm (fun i hi => (hf i hi).2) D C (heval r)
    rw [er,Nat.zero_add]
    exact Nat.le_trans ht (Nat.le_add_left _ _)
termination_by r.length
decreasing_by
  have ham := disjoint_charge R r' Eq hR (fun j hj => ⟨j,hS _ hj,rfl⟩)
    (fun _ _ _ _ _ e e' => e.trans e'.symm)
  omega

theorem packed {k d : Nat} (base : 2*d ≤ 2^(2^k))
    (c : Fin t → Eight A) (V : Fin t → A × A → Rat)
    (l : List A) (r : List (Fin t)) (hl : l.Nodup) (hr : r.Nodup)
    (hc : Covers c l r) (hu : Unique c r)
    (h : Tri (fun i => Earlier (c i)) (fun i => Current (c i)) r V) :
    (d*d) * r.length ≤ (d*d) * (l.length*(8*(2*d))) + (l.length*l.length)*81^k := by
  obtain ⟨L,R,hL,hR,hs,hLL,hcost,hcover,hdeg⟩ :=
    prune c (8*(2*d)) l r hl hr hc
  have ht : Tri (fun i => Earlier (c i)) (fun i => Current (c i)) R V :=
    fun j hj => ⟨(h j (hs j hj)).1,fun i e => (h j (hs j hj)).2 i (hs i e)⟩
  have hu' : Unique c R := fun i hi j hj => hu i (hs i hi) j (hs j hj)
  have hf : Frame (Pool c R R) (Active L) ([] : List (Fin t)) :=
    ⟨V,fun i => key (c i),by simp [Minor],by simp⟩
  have hi := chain base c V L R [] hL hR (by simp) (by simp) hcover hu' hdeg ht hf
  have hx : (3^k*3^k)*(3^k*3^k) = 81^k := by rw [←Nat.mul_pow,←Nat.mul_pow]
  rw [List.length_nil,Nat.add_zero,cart_length,hx] at hi
  have h₁ := Nat.mul_le_mul_left (d*d) hcost
  rw [Nat.mul_add,Nat.mul_add] at h₁
  have h₂ := Nat.mul_le_mul_right (81^k) (Nat.mul_le_mul hLL.length_le hLL.length_le)
  omega

end P1.Chronology
