import StarForks

/-!
# Bounding all wedges by a degree moment

Write b for the largest degree, and D for the sum of the degrees
of the at most five marked vertices. We have b+D ≤ k+46, since
the root of the fork forest was chosen in advance at a highest-degree
vertex. At unmarked vertices, only the parent tag can recur often.
-/

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

variable {B H : List (Fin n)} {r : List (Fin t)}

theorem maximum_of {A : Type} (l : List A) (f : A → Nat) (pos : 0 < l.length) :
    ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x := by
  induction l with
  | nil => simp at pos
  | cons a l ih =>
    by_cases h : 0 < l.length
    · obtain ⟨x,hx,mx⟩ := ih h
      rcases Nat.le_total (f x) (f a) with g|g
      · exact ⟨a,List.mem_cons_self, fun y hy => (List.mem_cons.mp hy).elim
          (fun e => by simp [e]) (fun z => Nat.le_trans (mx _ z) g)⟩
      exact ⟨x,List.mem_cons_of_mem _ hx,fun y hy => (List.mem_cons.mp hy).elim
        (fun e => e.symm ▸ g) (mx y)⟩
    have hl := List.length_eq_zero_iff.mp (show l.length = 0 by omega)
    subst l
    simp

theorem Pool.through (P : Pool T G E) (hs : Sparse T s)
    (nd : r.Nodup) (sub : r ⊆ s) (live : ∀ i ∈ r, Through T G z i) :
    r.length ≤ Anchor.bin (deg E z) := by
  apply PairCharge.count r nd (arms E z) (fun i e f => Meets T G i e f z)
    (fun _ _ _ p => p.flip)
  · intro i hi
    obtain ⟨e,f,p⟩ := live _ hi
    exact ⟨e,in_arms.mpr ⟨(P.mem _).mpr p.first,p.ez⟩,
      f,in_arms.mpr ⟨(P.mem _).mpr p.second,p.fz⟩,p.diff,p⟩
  exact fun _ hi _ _ _ _ => Meets.only hs (sub hi)

theorem Pool.total (P : Pool T G E) (hs : Sparse T s) (nd : r.Nodup)
    (sub : r ⊆ s) (live : ∀ i ∈ r, Wedge T G i) :
    r.length ≤ tally G (fun v => Anchor.bin (deg E v)) := by
  apply tally_cover (R := fun i z => Through T G z i) nd
  · exact fun _ hi => (live _ hi).meets hs (sub hi)
  intro v _
  exact P.through hs (List.filter_sublist.nodup nd) (fun _ h => sub (kept.mp h).1)
    (fun _ h => (kept.mp h).2)

theorem mark_cap (J : Giant T U G k) (P : Pool T G E) (hz : z ∈ G)
    (R : ForestBound E G z k B H L) :
    deg E z + tally B (deg E) ≤ k+46 := by
  have g := J.tally_degree P (List.nodup_cons.mpr ⟨R.nz,R.nd⟩)
    (fun _ h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ hz) (fun hb => R.sub hb))
  have h := Anchor.bin_mono (show (z::B).length ≤ 6 by rw [List.length_cons]; have := R.tiny; omega)
  rw [show Anchor.bin 6 = 15 by decide] at h
  rw [tally_cons] at g
  omega

theorem ForestBound.edge_cap (P : Pool T G E) (R : ForestBound E G z k B H L) :
    E.length ≤ k + tally B (deg E) := by
  have h : (without E L).length ≤ tally B (deg E) := by
    apply tally_cover (R := fun (e : Edge n) x => e x) (omit_nd L P.nd)
    · exact fun _ h => (R.paid _ (omitted.mp h).1).resolve_left (omitted.mp h).2
    intro b _
    exact size_of_subset (List.filter_sublist.nodup (omit_nd L P.nd))
      (fun _ h => in_arms.mpr ⟨(omitted.mp (kept.mp h).1).1,(kept.mp h).2⟩)
  have g := size_of_subset P.nd (omit_cover E L)
  rw [List.length_append] at g
  have := R.limit
  omega

theorem ForestBound.low (P : Pool T G E) (R : ForestBound E G z k B H L)
    (x : Fin n) (off : x ∉ B) : deg E x ≤ H.count x + 6 := by
  have h : (without (arms E x) (arms L x)).length ≤ B.length := by
    apply disjoint_charge _ _ (fun (e : Edge n) b => e ∈ arms E x ∧ b ∈ B ∧ e b)
      (omit_nd _ (P.arm_nd _))
    · intro e he
      obtain ⟨he',nf⟩ := omitted.mp he
      obtain ⟨b,hb,eb⟩ := (R.paid _ (in_arms.mp he').1).resolve_left
        (fun h => nf (in_arms.mpr ⟨h,(in_arms.mp he').2⟩))
      exact ⟨b,hb,he',hb,eb⟩
    exact fun _ _ _ _ _ p q => P.off p.1 q.1 p.2.2 q.2.2 (fun e => off (e.symm ▸ p.2.1))
  have g := size_of_subset (P.arm_nd x) (omit_cover (arms E x) (arms L x))
  rw [List.length_append] at g
  have := R.tiny
  have u := R.parent x
  unfold deg at *
  omega

noncomputable def price (E : List (Edge n)) (v : Fin n) := Anchor.bin (deg E v)

theorem high_sum (R : ForestBound E G z k B H L)
    (mx : ∀ v ∈ G, deg E v ≤ deg E z) :
    2*tally B (price E) ≤ deg E z * tally B (deg E) := by
  rw [←tally_scale,←tally_scale]
  apply tally_mono
  intro v hv
  have h := Nat.mul_le_mul_right (deg E v) (mx _ (R.sub hv))
  have g := bin_eq (deg E v)
  unfold price
  omega

theorem low_sum (J : Giant T U G k) (P : Pool T G E)
    (R : ForestBound E G z k B H L) (mx : ∀ v ∈ G, deg E v ≤ deg E z) :
    2*tally (without G B) (price E) ≤ deg E z*k + 65*k + 60 := by
  let C := without G B
  let f := fun v => H.count v
  have h : tally C f ≤ k := by
    have q := tally_count C (omit_nd _ J.conn.nd) H
    exact Nat.le_trans q (by rw [R.count]; exact R.limit)
  have len := size_of_subset (show C.Nodup from omit_nd _ J.conn.nd) (omit_sub _ _)
  have size := J.size
  have small : ∀ v ∈ C, deg E v ≤ f v + 6 := fun _ hv => R.low P _ (omitted.mp hv).2
  have total := tally_mono (r := C) (f := deg E) (g := fun v => f v + 6) small
  rw [tally_plus,tally_const] at total
  have cap : 2*tally C (price E) ≤ deg E z * tally C f + 5*tally C (deg E) := by
    rw [←tally_scale,←tally_scale,←tally_scale,←tally_plus]
    apply tally_mono
    intro v hv
    have q := Nat.mul_le_mul_left (deg E v) (small _ hv)
    have g := Nat.mul_le_mul_right (f v) (mx v (omitted.mp hv).1)
    have a := bin_eq (deg E v)
    unfold price
    rw [Nat.mul_add,Nat.mul_comm (deg E v) 6] at q
    omega
  have q := Nat.mul_le_mul_left (deg E z) h
  change 2*tally C (price E) ≤ _
  omega

structure Chief (G : List (Fin n)) (E : List (Edge n)) (k : Nat) (z : Fin n)
    (q : Nat) : Prop where
  root : z ∈ G
  size : deg E z + q = k
  square : q*q ≤ 112*k + 2640
  rest : (without E (arms E z)).length ≤ 2*q+46

theorem Giant.chief (J : Giant T U G k) (P : Pool T G E)
    (hs : Sparse T s) (nd : r.Nodup) (sub : r ⊆ s)
    (live : ∀ i ∈ r, Wedge T G i) (near : Anchor.bin k ≤ r.length+1290) :
    ∃ z q, Chief G E k z q := by
  obtain ⟨z,hz,mx⟩ := maximum_of G (deg E) J.conn.pos
  obtain ⟨B,H,L,R⟩ := J.forest P hz
  have a := mark_cap J P hz R
  have small := J.degree P hz
  have e := R.edge_cap P
  let q := k - deg E z
  have eq : deg E z+q = k := by unfold q; omega
  refine ⟨z,q,hz,eq,?_,?_⟩
  · have c : r.length ≤ tally G (price E) := P.total hs nd sub live
    have d := tally_partition (l := B) J.conn.nd (price E)
    have g := high_sum R mx
    have f := low_sum J P R mx
    have h := Nat.mul_le_mul_left (deg E z) a
    rw [Nat.mul_add,Nat.mul_add] at h
    have pb := Nat.mul_le_mul_right 46 small
    have id : q*q + 2*(deg E z*k) = k*k + deg E z * deg E z := by
      have := congrArg (fun v : Nat => v*v) eq
      grind
    have := bin_eq k
    omega
  have f : deg E z + (without E (arms E z)).length = E.length :=
    omit_len P.nd (P.arm_nd z) List.filter_sublist.subset
  omega

end Erasure.Star

#print axioms Erasure.Star.Giant.chief
