import Preclear
import SharpErasure

/-!
# A linear remainder for the ordinary two erasures

We process the retained indices in their true order. Old matrices are
modified only between distinct old blocks, after eliminating at most
one more row per lost block. The terminal charge is at most n²/8.
Including the preliminary n+1 rows and at most n−1 block losses gives
8t ≤ n² + 16n. The independent construction in SharpErasure gives
8t ≥ n² − 6n for any choice of modes at the specified length.

All claims here use a single total variable budget. These are ordinary
and ordered bounds with arbitrary rejection, not relative bounds with
a prescribed bad word.
-/

namespace Erasure

open Forest P1.Dynamic P1.Trace
open P1 (Eight)

variable {n t : Nat} {C : Fin t → Eight (Fin n)} {s : List (Fin t)}

private theorem start_stage (C : Fin t → Eight (Fin n)) :
    ∃ u : Stage C, u.r = [] ∧ u.table.blocks.length = n ∧ ∀ f, u.W f := by
  let u : Stage C := ⟨Table.start n,fun _ => True,Table.start_valid,
    ⟨trivial,fun _ _ _ _ _ => trivial⟩,fun _ _ _ _ => trivial,[],by simp,
    by simp,fun _ _ => 0,fun _ h => False.elim (by simp at h)⟩
  exact ⟨u,rfl,by simp [u,Table.start],fun _ => trivial⟩

private theorem append_stage (u : Stage C) (i : Fin t)
    (hm : ∀ j ∈ u.r, j < i)
    (ha : agree u.table (ends (C i)).1 (ends (C i)).2)
    (M : Ready.Mat n) (hc : Channel u.W M) (hf : M (ends (C i)) ≠ 0)
    (hk : ∀ j ∈ u.r, M (ends (C j)) = 0) :
    ∃ v : Stage C, v.table = u.table ∧ v.W = u.W ∧ v.r = i :: u.r := by
  let N := fun j => if j = i then M else u.mat j
  have hn : (i :: u.r).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (Fin.lt_irrefl i) (hm _ h),u.nd⟩
  have he : ∀ j ∈ i :: u.r, agree u.table (ends (C j)).1 (ends (C j)).2 := by
    intro j hj
    rcases List.mem_cons.mp hj with h | h
    · subst j; exact ha
    exact u.inside j h
  have ht : Tri (OK u.W C) (Fail u.W C) (i :: u.r) N := by
    intro j hj
    rcases List.mem_cons.mp hj with h | h
    · subst j
      simp only [N,if_pos rfl]
      refine ⟨⟨hc,hf⟩,fun k hk' hki => ⟨hc,hk k ?_⟩⟩
      exact (List.mem_cons.mp hk').resolve_left (by omega)
    have hi := hm j h
    simp only [N,if_neg (show j ≠ i by omega)]
    refine ⟨(u.tri j h).1,fun k hk' hkj => (u.tri j h).2 k ?_ hkj⟩
    exact (List.mem_cons.mp hk').resolve_left (by omega)
  exact ⟨⟨u.table,u.W,u.valid,u.closed,u.stable,i :: u.r,hn,he,N,ht⟩,rfl,rfl,rfl⟩

private theorem restrict (hs : Prepared C s) {r : List (Fin t)} (hr : r.Nodup)
    (h : r ⊆ s) : Prepared C r := by
  refine ⟨hr,fun i hi => hs.rows _ (h hi),?_⟩
  intro i hi
  obtain ⟨M,hM,hf,hg⟩ := hs.hit i (h hi)
  exact ⟨M,hM,hf,fun _ hk he => hg _ (h hk) he⟩

/-- Reverse induction on the set of processed indices. The inductive
    construction always inserts its largest index last. -/
theorem Prepared.process {s : List (Fin t)} (hs : Prepared C s) :
    ∃ u : Stage C, u.r ⊆ s ∧ s.length + u.table.blocks.length ≤ u.r.length + n ∧
      ∀ i, (∀ j ∈ s, j ≤ i) → ∀ f, prefixSpace C i f → u.W f := by
  by_cases hnil : s = []
  · obtain ⟨u,hr,hb,h⟩ := start_stage C
    subst s
    exact ⟨u,by simp [hr],by simp [hr,hb],fun _ _ _ _ => h _⟩
  have hpos := List.length_pos_iff.mpr hnil
  obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos hpos
  obtain ⟨i,hi,_,maxi⟩ := last s (fun _ => True) ⟨a,ha,trivial⟩
  have hsm := List.length_erase_of_mem hi
  have h' : Prepared C (s.erase i) := restrict hs (hs.nd.erase _) List.erase_subset
  obtain ⟨u,hsub,hu,hk⟩ := h'.process
  have hk' := hk i (fun j hj => maxi j (List.erase_subset hj) trivial)
  obtain ⟨v,hv,inside⟩ := Stage.install (i := i) hk' (fun _ h => h _ (Fin.le_refl _))
    (hs.rows i hi)
  have subt : v.r ⊆ s.erase i := fun _ h => hsub (hv.sub h)
  have sub : v.r ⊆ s := fun _ h => List.erase_subset (subt h)
  have lt (j) (hj : j ∈ v.r) : j < i := by
    have := (hs.nd.mem_erase_iff.mp (subt hj)).1
    have he := maxi j (sub hj) trivial
    omega
  obtain ⟨M,hM,hf,hpass⟩ := hs.hit _ hi
  have hm : Channel v.W M := ⟨hM.sym,hM.diag,fun x => hv.keep _ (hM.col x)⟩
  obtain ⟨w,hw,he,hr⟩ := append_stage v i lt inside M hm hf
    (fun j hj => hpass j (sub hj) (lt _ hj))
  refine ⟨w,?_,?_,?_⟩
  · rw [hr]
    intro j hj
    rcases List.mem_cons.mp hj with eq | h
    · exact eq ▸ hi
    exact sub h
  · rw [hw,hr,List.length_cons]
    have := hv.price
    omega
  rw [he]
  intro j h f hf
  apply hv.keep
  intro k hk
  have := h i hi
  exact hf k (by omega)
termination_by s.length
decreasing_by omega

theorem Prepared.bound (hs : Prepared C s) (hn : 0 < n) :
    8*s.length + 8 ≤ n^2 + 8*n := by
  obtain ⟨u,_,h,_⟩ := hs.process
  obtain ⟨b,hb,_⟩ := u.valid.cover ⟨0,hn⟩
  have hpos := List.length_pos_of_mem hb
  have := u.terminal
  omega

theorem Chain.linear {m : Fin t → Mode} (h : Chain n t m) : 8*t ≤ n^2 + 16*n := by
  obtain ⟨C,σ,_,hbad,hgood⟩ := h.toQ
  by_cases hn : 0 < n
  · obtain ⟨s,hl,hs⟩ := Preclear.prepare hbad hgood
    have := hs.bound hn
    omega
  by_cases ht : 0 < t
  · have := (C ⟨0,ht⟩).1.isLt
    omega
  omega

theorem Private.linear {m : Fin t → Mode} (h : Private n t m) : 8*t ≤ n^2 + 16*n :=
  h.chain.linear

theorem interval (n : Nat) :
    (∀ m : Fin (atBudget n) → Mode, Private n (atBudget n) m ∧ n^2 ≤ 8*atBudget n + 6*n) ∧
    (∀ t (m : Fin t → Mode), Chain n t m → 8*t ≤ n^2 + 16*n) :=
  ⟨matching n,fun _ _ h => h.linear⟩

end Erasure

#print axioms Erasure.Prepared.process
#print axioms Erasure.Chain.linear
#print axioms Erasure.Private.linear
#print axioms Erasure.interval
