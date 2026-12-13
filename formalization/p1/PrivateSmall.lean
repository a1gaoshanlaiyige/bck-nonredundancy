import PrivatePath
import PrivateFan
import StarGiant

/-!
# Ordinary private families on at most six variables

The lower bound uses Latin exact-one tests for any prescribed mode
sequence. The upper bound is structural, not an extrapolation from
a search. A nonlinear witness forces a fan on five distinct columns.
The fan takes only five states. If an outside column remains, one
pair agreeing on the fan can occur, but deleting one row of such a
pair leaves an injective projection.
-/

namespace Erasure.Star
open Latin
variable {n t : Nat} {m : Fin t → Mode} {T : Table n t m}
    {U L : List (Fin n)} {i j h k : Fin t} {x y a b z : Fin n}

private theorem agree_all (u : Reps T U) (p : ∀ v ∈ U, T.w i v = T.w j v) : i = j := by
  apply T.unique
  funext v
  obtain ⟨v',hv',e⟩ := u.cover v
  rw [e,e j,p v' hv']

private theorem both_avoid (u : Reps T U) (sub : U ⊆ L ++ [a])
    (p : ∀ v ∈ L, T.w h v = T.w k v) (ne : h ≠ k) :
    ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U,
    one (T.w h x) (T.w h y) (T.w h z) → one (T.w k x) (T.w k y) (T.w k z) →
    x ∈ L ∧ y ∈ L ∧ z ∈ L := by
  have bit : T.w h a ≠ T.w k a := by
    intro e
    refine ne (agree_all u (fun v hv => ?_))
    rcases List.mem_append.mp (sub hv) with hl | ha
    · exact p v hl
    rwa [List.mem_singleton.mp ha]
  intro x hx y hy z hz o o'
  have test (v) (hv : v ∈ U) :
      (v ∈ L ∧ (T.w h v).toNat = (T.w k v).toNat) ∨
      ((T.w h v).toNat = (T.w h a).toNat ∧ (T.w k v).toNat = (T.w k a).toNat) := by
    rcases List.mem_append.mp (sub hv) with hl|ha
    · exact .inl ⟨hl,congrArg Bool.toNat (p _ hl)⟩
    rw [List.mem_singleton.mp ha]
    exact .inr ⟨rfl,rfl⟩
  have d : (T.w h a).toNat ≠ (T.w k a).toNat := by
    cases e : T.w h a <;> cases f : T.w k a <;> simp [e,f] at bit ⊢
  have ox := test x hx
  have oy := test y hy
  have oz := test z hz
  unfold one at o o'
  rcases ox with ⟨lm,eq⟩|oᵥ <;> rcases oy with ⟨ln,en⟩|oᵥ <;> rcases oz with ⟨lo,eo⟩|oᵥ
  · exact ⟨lm,ln,lo⟩
  all_goals omega

private theorem erase_inj (u : Reps T U) (sub : U ⊆ L ++ [a])
    (p : ∀ v ∈ L, T.w i v = T.w j v) (ne : j ≠ i)
    (hi : h ≠ i) (ki : k ≠ i) (q : ∀ v ∈ L, T.w h v = T.w k v) : h = k := by
  apply Classical.byContradiction
  intro neq
  have avoid := both_avoid u sub q neq
  rcases u.row i with ⟨x,hx,y,hy,z,hz,o⟩|g
  · obtain ⟨lx,ly,lz⟩ := avoid _ hx _ hy _ hz ((o h).mpr hi) ((o k).mpr ki)
    have all := (o j).mpr ne
    rw [←p _ lx,←p _ ly,←p _ lz] at all
    exact (o i).mp all rfl
  obtain ⟨g⟩ := g
  have lr := (avoid _ g.memX _ g.memA _ g.memR (g.top h) (g.top k)).2.2
  have lu := (avoid _ g.memB _ g.memY _ g.memU (g.bottom h) (g.bottom k)).2.2
  have both := (g.spot i).mpr rfl
  rw [p _ lr,p _ lu] at both
  exact ne ((g.spot j).mp both)

theorem Table.upper_six (T : Table n t m) (hn : n ≤ 6) : t ≤ n := by
  apply Nat.le_of_not_gt
  intro many
  obtain ⟨U,u⟩ := T.reps
  obtain ⟨i,g,free⟩ := u.unpinned many
  obtain ⟨z,hz,a,ha,b,hb,l,r,nd⟩ := g.fan u free hn
  let L := [z,g.r,a,g.u,b]
  have sub : L ⊆ U := by
    intro x hx
    have hr := g.memR
    have hu := g.memU
    simp [L] at hx
    grind
  have small := size_of_subset u.nd (r := List.finRange n) (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at small
  have num : 5 + (without U L).length = U.length := omit_len u.nd nd sub
  have cover := omit_cover U L
  by_cases ex : ∃ j k, k ≠ j ∧ ∀ v ∈ L, T.w j v = T.w k v
  · obtain ⟨j,k,ne,p⟩ := ex
    cases h : without U L with
    | nil =>
      rw [h,List.append_nil] at cover
      exact ne (agree_all u (fun v hv => p _ (cover hv))).symm
    | cons x o =>
      rw [h] at num
      rw [List.length_cons] at num
      have emp : o = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [h,emp] at cover
      have avoid : ∀ j' ∈ (List.finRange t).erase j, j' ≠ j := by
        intro j' hj' eq
        subst j'
        exact (P1.Ordered.indices t).not_mem_erase hj'
      have sz := fan_charge l r _ ((P1.Ordered.indices t).erase j)
        (fun u' hu' v hv => erase_inj u cover p ne (avoid _ hu') (avoid _ hv))
      rw [List.length_erase_of_mem (List.mem_finRange j),List.length_finRange] at sz
      omega
  have sz := fan_charge l r _ (P1.Ordered.indices t) (fun j _ k _ eq =>
    Classical.byContradiction fun ne => ex ⟨j,k,Ne.symm ne,eq⟩)
  rw [List.length_finRange] at sz
  omega

theorem exact_small (m : Fin t → Mode) (hn : n ≤ 6) : Private n t m ↔ t ≤ n := by
  refine ⟨?_, linear_lower m⟩
  intro p
  obtain ⟨T⟩ := table_iff.mp p
  exact T.upper_six hn

end Erasure.Star

#print axioms Erasure.Star.Table.upper_six
#print axioms Erasure.Star.exact_small
