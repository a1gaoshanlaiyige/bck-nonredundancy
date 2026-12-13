import StarRimPairs

/-!
# Joint cost of marked and unmarked centres

Do not charge the chief twice: remove its arms before summing the
incidences of all the other centres. Count the remaining unmarked
parent tags, and bound the sum of the largest marked and largest
unmarked degree by the three-centre intersection estimate.
-/

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

variable {B H : List (Fin n)} {g q : Nat}

theorem ForestBound.leftover (P : Pool T G E) (R : ForestBound E G z k B H L)
    (C : Chief G E k z q) (nd : V.Nodup)
    (side : ∀ v ∈ V, v ≠ z ∧ v ∉ B)
    (cap : ∀ v ∈ V, deg E v ≤ g) :
    2*tally V (price E) ≤ g*(q+6) + 6*tally V (deg (without E (arms E z))) := by
  let M := without E (arms E z)
  let f := fun v => H.count v
  have count : tally V f ≤ q + 6 := by
    have zoff : z ∉ V := fun h => (side _ h).1 rfl
    have eq := C.size
    have sum := tally_count (z::V) (List.nodup_cons.mpr ⟨zoff,nd⟩) H
    rw [tally_cons,R.count] at sum
    have s := R.low P z R.nz
    have u := R.limit
    unfold f
    omega
  have moment : 2*tally V (price E) ≤ g * tally V f + 6*tally V (deg M) := by
    rw [←tally_scale,←tally_scale,←tally_scale,←tally_plus]
    apply tally_mono
    intro v hv
    have a : deg E v ≤ f v+6 := R.low P _ (side _ hv).2
    have b : deg E v ≤ deg M v+1 := degree_omit P (side _ hv).1
    have c := cap _ hv
    have h := bin_eq (deg E v)
    unfold price
    cases h' : deg E v with
    | zero => simp [Anchor.bin]
    | succ r =>
      have e := Nat.mul_le_mul_left r (show r+1 ≤ f v+6 by omega)
      have u := Nat.mul_le_mul_right (f v) (show r ≤ g by omega)
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at e
      rw [h',show (r+1)*(r+1) = r*r+2*r+1 by grind] at h
      omega
  exact Nat.le_trans moment (Nat.add_le_add_right (Nat.mul_le_mul_left g count) _)

theorem ForestBound.balance_arms (P : Pool T G E) (R : ForestBound E G z k B H L)
    (C : Chief G E k z q) (nd : V.Nodup) (off : ∀ v ∈ V, v ∉ B) :
    tally V (deg (without E (arms E z))) ≤ 3*q + 2*tally B (deg E) + 5 := by
  let M := without E (arms E z)
  have bn : (B++V).Nodup :=
    List.nodup_append.mpr ⟨R.nd,nd,fun _ h _ t eq => off _ t (eq ▸ h)⟩
  have inc : tally (B++V) (deg M) ≤ 3*M.length := sum_incidence P (omit_sub _ _) bn
  rw [tally_merge] at inc
  have paid : tally B (deg E) ≤ tally B (fun v => deg M v + 1) :=
    tally_mono fun v h => degree_omit P (fun eq => R.nz (eq ▸ h))
  rw [tally_plus,tally_const,Nat.mul_one] at paid
  have eq : deg E z + M.length = E.length :=
    omit_len P.nd (P.arm_nd z) List.filter_sublist.subset
  have limit := R.edge_cap P
  have size := C.size
  have tiny := R.tiny
  change tally V (deg M) ≤ _
  omega

theorem Chief.moment (J : Giant T U G k) (P : Pool T G E) (C : Chief G E k z q)
    (mx : ∀ v ∈ G, deg E v ≤ deg E z) :
    ∃ d g, d ≤ deg E z ∧ d ≤ q+4 ∧ g ≤ deg E z ∧ d+g ≤ q+10 ∧
      2*(k*q) ≤ q*q + 30*q + 1621 + g*(q+6) + d*(q+46) := by
  obtain ⟨B,H,L,R⟩ := J.forest P C.root
  let V := without G (z::B)
  have nv : V.Nodup := omit_nd _ J.conn.nd
  have pos : 0 < V.length := by
    have a := size_of_subset J.conn.nd (omit_cover G (z::B))
    rw [List.length_append,List.length_cons] at a
    have := J.refined.1
    have := J.threshold
    have := R.tiny
    unfold V
    omega
  have side (v) (hv : v ∈ V) : v ≠ z ∧ v ∉ B := by
    simpa using (omitted.mp hv).2
  obtain ⟨y,hy,cap⟩ := maximum_of V (deg E) pos
  have seen := (omitted.mp hy).1
  have near := C.second J P seen (side y hy).1
  let g := deg E y
  let d := min (min (deg E z) (q+4)) (q+10-g)
  have eq := C.size
  have small : ∀ v ∈ B, deg E v ≤ d := by
    intro v hv
    have vz : v ≠ z := fun t => R.nz (t ▸ hv)
    have yz := (side y hy).1
    have vy : v ≠ y := fun t => (side y hy).2 (t ▸ hv)
    have a := J.tally_degree P (H := [v,y,z]) (by simp [vz,yz,vy])
      (by simp [R.sub hv,seen,C.root])
    rw [tally_cons,tally_cons,tally_cons,tally_nil,
      show Anchor.bin [v,y,z].length = 3 by simp;decide] at a
    have b := C.second J P (R.sub hv) vz
    have c := mx _ (R.sub hv)
    unfold d g
    omega
  refine ⟨d,g,by unfold d;omega,by unfold d;omega,mx _ seen,?_,?_⟩
  · unfold d g; omega
  have high : 2*tally B (price E) + tally B (deg E) ≤ d * tally B (deg E) := by
    rw [←tally_scale,←tally_scale,←tally_plus]
    apply tally_mono
    intro v h
    unfold price
    rw [bin_eq]
    exact Nat.mul_le_mul_right _ (small v h)
  have low := R.leftover P C nv side cap
  have rem := R.balance_arms P C nv (fun _ h => (side _ h).2)
  have marks := mark_cap J P C.root R
  have fee := Nat.mul_le_mul_left (d+11) (show tally B (deg E) ≤ q+46 by omega)
  rw [Nat.add_mul,Nat.add_mul] at fee
  have total := J.both_axes P
  have cut := tally_partition (l := z::B) J.conn.nd (price E)
  rw [tally_cons] at cut
  have sq : deg E z*deg E z + 2*(k*q) = k*k+q*q := by rw [←eq]; grind
  have u := bin_eq k
  have v : 2*price E z + deg E z = deg E z * deg E z := bin_eq _
  unfold V at *
  unfold g
  omega

end Erasure.Star

#print axioms Erasure.Star.Chief.moment
