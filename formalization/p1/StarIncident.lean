import StarRim

/-!
# Local incidence in place of a global degree cap

Sharpen the estimate at unmarked centres with three incidences per
edge. At marked centres the maximum and the second-degree bound
are both available. The first pair of moment bounds forces q ≤ 47;
the direct residual charge then excludes all positive deficits.
-/

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

variable {B H : List (Fin n)} {q : Nat} {r : List (Fin t)}

theorem Giant.leader (J : Giant T U G k) (P : Pool T G E)
    (hs : Sparse T s) (nd : r.Nodup) (sub : r ⊆ s)
    (live : ∀ i ∈ r, Wedge T G i) (near : Anchor.bin k ≤ r.length+1290) :
    ∃ z q, Chief G E k z q ∧ ∀ v ∈ G, deg E v ≤ deg E z := by
  obtain ⟨a,d,chief⟩ := J.chief P hs nd sub live near
  obtain ⟨z,hz,mx⟩ := maximum_of G (deg E) J.conn.pos
  obtain ⟨B,H,L,R⟩ := J.forest P hz
  have a := mark_cap J P hz R
  have small := J.degree P hz
  have e := R.edge_cap P
  let q := k - deg E z
  have eq : deg E z+q = k := by unfold q; omega
  refine ⟨z,q,⟨hz,eq,?_,?_⟩,mx⟩
  · have h := mx _ chief.root
    have := chief.size
    have le : q ≤ d := by omega
    exact Nat.le_trans (Nat.mul_le_mul le le) chief.square
  have f : deg E z + (without E (arms E z)).length = E.length :=
    omit_len P.nd (P.arm_nd z) List.filter_sublist.subset
  omega

theorem low_incidence (J : Giant T U G k) (P : Pool T G E)
    (R : ForestBound E G z k B H L) (mx : ∀ v ∈ G, deg E v ≤ deg E z) :
    2*tally (without G B) (price E) ≤ deg E z*k + 15*E.length := by
  let C := without G B
  let f := fun v => H.count v
  have nd : C.Nodup := omit_nd _ J.conn.nd
  have h : tally C f ≤ k :=
    Nat.le_trans (tally_count C nd H) (by rw [R.count]; exact R.limit)
  have total := sum_incidence P (List.Subset.refl E) nd
  have cap : 2*tally C (price E) ≤ deg E z * tally C f + 5*tally C (deg E) := by
    rw [←tally_scale,←tally_scale,←tally_scale,←tally_plus]
    apply tally_mono
    intro v hv
    have sm : deg E v ≤ f v + 6 := R.low P _ (omitted.mp hv).2
    have q := Nat.mul_le_mul_left (deg E v) sm
    have g := Nat.mul_le_mul_right (f v) (mx v (omitted.mp hv).1)
    have a := bin_eq (deg E v)
    unfold price
    rw [Nat.mul_add,Nat.mul_comm (deg E v) 6] at q
    omega
  have q := Nat.mul_le_mul_left (deg E z) h
  change 2*tally C (price E) ≤ _
  omega

theorem Chief.stage_one (J : Giant T U G k) (P : Pool T G E)
    (C : Chief G E k z q) (mx : ∀ v ∈ G, deg E v ≤ deg E z)
    (hs : Sparse T s) (nd : r.Nodup) (sub : r ⊆ s)
    (live : ∀ i ∈ r, Wedge T G i) (near : Anchor.bin k ≤ r.length+1290) :
    q*q + 31*q ≤ 62*k + 3270 ∧ k*q ≤ q*q + 16*k + 65*q + 3454 := by
  obtain ⟨B,H,L,R⟩ := J.forest P C.root
  have eq := C.size
  have a := mark_cap J P C.root R
  have tot := R.edge_cap P
  have sum : r.length ≤ tally G (price E) := P.total hs nd sub live
  have cut := tally_partition (l := B) J.conn.nd (price E)
  have low := low_incidence J P R mx
  have bill (d) (small : ∀ v ∈ B, deg E v ≤ d) :
      k*q ≤ d*(q+46)+16*k+15*q+3270 := by
    have high : 2*tally B (price E) ≤ d*tally B (deg E) := by
      rw [←tally_scale,←tally_scale]
      apply tally_mono
      intro v hv
      have h := Nat.mul_le_mul_right (deg E v) (small v hv)
      have g := bin_eq (deg E v)
      unfold price
      omega
    have h := Nat.mul_le_mul_left d (show tally B (deg E) ≤ q+46 by omega)
    have id : deg E z*k + k*q = k*k := by rw [Nat.mul_comm k q,←Nat.add_mul,eq]
    have := bin_eq k
    omega
  have b := bill (deg E z) (fun _ h => mx _ (R.sub h))
  have c := bill (q+4) (fun _ h => C.second J P (R.sub h) (fun e => R.nz (e ▸ h)))
  have id : deg E z*(q+46)+q*q+46*q = k*q+46*k := by
    have := congrArg (fun i : Nat => i*(q+46)) eq
    grind
  rw [show (q+4)*(q+46) = q*q + 50*q + 184 by grind] at c
  omega

theorem small_deficit (hk : 284 ≤ k)
    (square : q*q + 31*q ≤ 62*k + 3270)
    (quad : k*q ≤ q*q + 16*k + 65*q + 3454) : q ≤ 47 := by
  have low : 2*q ≤ k := by
    apply Classical.byContradiction
    intro hn
    have c := Nat.mul_le_mul (show k ≤ 2*q by omega) (show k ≤ 2*q by omega)
    rw [show 2*q*(2*q) = 4*(q*q) by grind] at c
    have := Nat.mul_le_mul_right k hk
    omega
  apply Classical.byContradiction
  intro hn
  have pay := Nat.mul_le_mul_left (k-(q+113)) (show 48 ≤ q by omega)
  rw [Nat.sub_mul,Nat.sub_mul,Nat.add_mul,Nat.add_mul] at pay
  have z := Nat.mul_le_mul_right q (show q+113 ≤ k by omega)
  rw [Nat.add_mul] at z
  omega

theorem eliminate_deficit {b : Nat} (hk : 284 ≤ k)
    (size : b + q = k) (small : q ≤ 47)
    (broad : 2*Anchor.bin k ≤ 2*Anchor.bin b + (q+4)*(3*(2*q+46)) + 2580)
    (tight : 2*Anchor.bin k ≤ 2*Anchor.bin b + (q+4)*(3*(6*q+20)) + 92*q + 76) :
    q = 0 := by
  have id : b*b + 2*(k*q) = k*k + q*q := by subst k; grind
  have a := bin_eq k
  have c := bin_eq b
  rw [show (q+4)*(3*(2*q+46)) = 6*(q*q) + 162*q + 552 by grind] at broad
  rw [show (q+4)*(3*(6*q+20)) = 18*(q*q) + 132*q + 240 by grind] at tight
  have kq := Nat.mul_le_mul_right q hk
  have mid : q ≤ 9 := by
    apply Classical.byContradiction
    intro hn
    have pay := Nat.mul_le_mul_left (47-q) (show 10 ≤ q by omega)
    rw [Nat.sub_mul,Nat.sub_mul] at pay
    have z := Nat.mul_le_mul_right q small
    omega
  by_cases h : q ≤ 1
  · rcases (show q = 0 ∨ q = 1 by omega) with e|e
    · exact e
    subst q
    simp at tight id kq
    omega
  have sq := Nat.mul_le_mul_right q mid
  omega

theorem Chief.rim_bound (J : Giant T U G k) (P : Pool T G E)
    (C : Chief G E k z q) (hs : Sparse T s)
    (nd : r.Nodup) (sub : r ⊆ s) (live : ∀ i ∈ r, Wedge T G i) :
    let W := keep r (Through T G z)
    W.Nodup ∧ W ⊆ s ∧ (∀ i ∈ W, Through T G z i) ∧
      2*r.length ≤ 2*W.length + (q+4)*(3*(without E (arms E z)).length) ∧
      W.length ≤ Anchor.bin (deg E z) := by
  intro W
  have nw : W.Nodup := List.filter_sublist.nodup nd
  have part : W ⊆ r := List.filter_sublist.subset
  have sw : W ⊆ s := fun _ h => sub (part h)
  have on : ∀ i ∈ W, Through T G z i := fun _ h => (kept.mp h).2
  have total := omit_len nd nw part
  have left := P.through hs nw sw on
  have right := C.outside J P hs (omit_nd W nd) (fun _ h => sub (omitted.mp h).1)
    (fun _ h => live _ (omitted.mp h).1)
    (fun _ h g => (omitted.mp h).2 (kept.mpr ⟨(omitted.mp h).1,g⟩))
  exact ⟨nw,sw,on,by omega,left⟩

theorem Giant.full_star (J : Giant T U G k) (P : Pool T G E) (hk : 284 ≤ k) :
    ∃ z, deg E z = k ∧ ∃ s W : List (Fin t), Sparse T s ∧ W.Nodup ∧ W ⊆ s ∧
      (∀ i ∈ W, Through T G z i) ∧ Anchor.bin k ≤ W.length + 135 := by
  obtain ⟨s,r,_,hs,nr,sr,live,near⟩ := J.wedges
  obtain ⟨z,q,C,mx⟩ := J.leader P hs nr sr live near
  obtain ⟨sq,quad⟩ := C.stage_one J P mx hs nr sr live near
  obtain ⟨_,_,_,b₁,b₂⟩ := C.rim_bound J P hs nr sr live
  have a := Nat.mul_le_mul_left (q+4) (Nat.mul_le_mul_left 3 C.rest)
  obtain ⟨v,nv,loss,hv⟩ := J.trim
  obtain ⟨nw,sw,wedge,budget,lean⟩ := C.budget J P hv nv loss
  obtain ⟨nd,sub,on,pay,cap⟩ := C.rim_bound J P hv nw sw wedge
  have b := Nat.mul_le_mul_left (q+4) (Nat.mul_le_mul_left 3 (C.refine J P))
  have zero := eliminate_deficit hk C.size (small_deficit hk sq quad) (by omega) (by omega)
  have e := C.size
  have cost := lean zero
  subst q
  simp only [Nat.add_zero,Nat.zero_add,Nat.mul_zero] at e b pay
  exact ⟨z,e,v,_,hv,nd,sub,on,by omega⟩

end Erasure.Star

#print axioms Erasure.Star.Chief.stage_one
#print axioms Erasure.Star.eliminate_deficit
#print axioms Erasure.Star.Giant.full_star
