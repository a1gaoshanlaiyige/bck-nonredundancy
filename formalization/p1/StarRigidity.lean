import StarDegrees

/-!
# The second degree bound and the missing-arm equation

Let q be the deficit of the chief star from size k. Every other
label has degree at most q+4 by the two-centre estimate. At most
one edge there belongs to the chief star; charge all remaining
wedges to incidences outside it. This turns q = O(√k) into q = 0.
-/

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

variable {q : Nat} {r : List (Fin t)}

theorem Chief.second (J : Giant T U G k) (P : Pool T G E)
    (C : Chief G E k z q) (hv : x ∈ G) (ne : x ≠ z) :
    deg E x ≤ q + 4 := by
  have h := J.tally_degree P (H := [x,z]) (by simp [ne]) (by simp [hv,C.root])
  have eq := C.size
  rw [tally_cons,tally_cons,tally_nil,show Anchor.bin [x,z].length = 1 by simp;decide] at h
  omega

theorem Chief.refine (J : Giant T U G k) (P : Pool T G E) (C : Chief G E k z q) :
    (without E (arms E z)).length ≤ 6*q+20 := by
  obtain ⟨B,H,L,R⟩ := J.forest P C.root
  have h := R.edge_cap P
  have u : tally B (deg E) ≤ tally B (fun _ => q+4) :=
    tally_mono fun _ hb => C.second J P (R.sub hb) (fun t => R.nz (t ▸ hb))
  rw [tally_const] at u
  have v := Nat.mul_le_mul_right (q+4) R.tiny
  have f : deg E z + (without E (arms E z)).length = E.length :=
    omit_len P.nd (P.arm_nd z) List.filter_sublist.subset
  have := C.size
  omega

theorem count_inside {A : Type} {r l : List A} (nd : r.Nodup) (p : A → Prop)
    (h : ∀ a ∈ r, p a → a ∈ l) : (keep r p).length ≤ l.length :=
  size_of_subset (List.filter_sublist.nodup nd)
    (fun _ hv => h _ (kept.mp hv).1 (kept.mp hv).2)

theorem Ordinary.small (g : Ordinary T G e) {V : List (Fin n)} (nd : V.Nodup) :
    (keep V e).length ≤ 3 := by
  obtain ⟨x,a,b,h⟩ := g
  exact count_inside (l := [x,a,b]) nd e (fun v _ hv => by simpa using (h.mark v).mp hv)

theorem sum_incidence (P : Pool T G E) (sub : L ⊆ E) (nd : V.Nodup) :
    tally V (deg L) ≤ 3 * L.length := by
  classical
  induction L with
  | nil => simp [show deg ([] : List (Edge n)) = (fun _ => 0) by
      funext x; simp [deg,arms,keep],tally_const]
  | cons e L ih =>
    have prev := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    have cap := ((P.mem e).mp (sub List.mem_cons_self)).small nd
    let hit := fun v => if e v then 1 else 0
    have id : deg (e::L) = (fun v => hit v + deg L v) := by
      funext v
      by_cases h : e v <;> simp [deg,arms,keep,List.filter,hit,h,Nat.add_comm]
    have len (l : List (Fin n)) : tally l hit = (keep l e).length := by
      induction l with
      | nil => simp [keep]
      | cons v l ih =>
        by_cases h : e v <;> simp [hit,h,keep,List.filter,Nat.add_comm] at ih ⊢ <;> omega
    rw [id,tally_plus,len,List.length_cons]
    omega

theorem degree_omit (P : Pool T G E) (ne : x ≠ z) :
    deg E x ≤ deg (without E (arms E z)) x + 1 := by
  let M := without E (arms E z)
  let B := without (arms E x) (arms M x)
  have lift (e : Edge n) (h : e ∈ B) : e ∈ arms E z ∧ e x := by
    obtain ⟨a,b⟩ := omitted.mp h
    obtain ⟨g,v⟩ := in_arms.mp a
    exact ⟨Classical.byContradiction (fun nh => b (in_arms.mpr ⟨omitted.mpr ⟨g,nh⟩,v⟩)),v⟩
  have c : B.length ≤ [z].length := by
    apply disjoint_charge _ _ (fun _ _ => True) (omit_nd _ (P.arm_nd _))
    · exact fun _ _ => ⟨_,List.mem_singleton.mpr rfl,trivial⟩
    exact fun _ e _ f _ _ _ => P.off (lift _ e).1 (lift _ f).1
      (lift _ e).2 (lift _ f).2 (Ne.symm ne)
  have g := size_of_subset (P.arm_nd x) (omit_cover (arms E x) (arms M x))
  rw [List.length_append] at g
  unfold B at c
  simp only [List.length_cons,List.length_nil] at c
  change (arms E x).length ≤ (arms M x).length + 1
  omega

theorem Chief.outside (J : Giant T U G k) (P : Pool T G E)
    (C : Chief G E k z q) (hs : Sparse T s) (nd : r.Nodup) (sub : r ⊆ s)
    (live : ∀ i ∈ r, Wedge T G i) (miss : ∀ i ∈ r, ¬Through T G z i) :
    2*r.length ≤ (q+4) * (3*(without E (arms E z)).length) := by
  let V := without G [z]
  let M := without E (arms E z)
  have cap : r.length ≤ tally V (price E) := by
    apply tally_cover (R := fun i z => Through T G z i) nd
    · intro i hi
      obtain ⟨v,hv,h⟩ := (live _ hi).meets hs (sub hi)
      exact ⟨v,omitted.mpr ⟨hv,fun g => miss _ hi ((List.mem_singleton.mp g) ▸ h)⟩,h⟩
    intro v _
    exact P.through hs (List.filter_sublist.nodup nd) (fun _ h => sub (kept.mp h).1)
      (fun _ h => (kept.mp h).2)
  have sum := sum_incidence P (show M ⊆ E from omit_sub _ _) (show V.Nodup from omit_nd _ J.conn.nd)
  refine Nat.le_trans (Nat.mul_le_mul_left 2 cap) (Nat.le_trans ?_ (Nat.mul_le_mul_left (q+4) sum))
  rw [←tally_scale,←tally_scale]
  apply tally_mono
  intro v hv
  obtain ⟨g,off⟩ := omitted.mp hv
  have ne : v ≠ z := fun e => off (List.mem_singleton.mpr e)
  have upper := Nat.mul_le_mul_left (deg E v) (degree_omit P ne)
  have limit := Nat.mul_le_mul_right (deg M v) (C.second J P g ne)
  have eq := bin_eq (deg E v)
  rw [Nat.mul_add,Nat.mul_one] at upper
  unfold price
  unfold M at *
  omega

theorem no_deficit {k b q : Nat} (hk : 2834 ≤ k)
    (size : b+q = k) (square : q*q ≤ 112*k+2640)
    (cover : 2*Anchor.bin k ≤ 2*Anchor.bin b + (q+4)*(3*(2*q+46)) + 2580) :
    q = 0 := by
  have fraction : 5*q ≤ k := by
    apply Classical.byContradiction
    intro bad
    have e := Nat.mul_le_mul (show k ≤ 5*q by omega) (show k ≤ 5*q by omega)
    have l := Nat.mul_le_mul_right k hk
    rw [show 5*q*(5*q) = 25*(q*q) by grind] at e
    omega
  have gap : (q+4)*(3*(2*q+46)) = 6*(q*q) + 162*q + 552 := by grind
  have id : b*b + 2*k*q = k*k + q*q := by
    subst k
    grind
  have a := bin_eq k
  have c := bin_eq b
  have cost : 2*k*q ≤ 7*(q*q) + 163*q + 3132 := by omega
  by_cases h : q ≤ 2
  · rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;> simp at cost ⊢ <;> omega
  have l := Nat.mul_le_mul_right q hk
  have g := Nat.mul_le_mul_right q fraction
  rw [Nat.mul_assoc] at cost g
  omega

theorem Chief.dense (J : Giant T U G k) (P : Pool T G E) (hk : 2834 ≤ k)
    (C : Chief G E k z q) (hs : Sparse T s) (nd : r.Nodup) (sub : r ⊆ s)
    (live : ∀ i ∈ r, Wedge T G i) (near : Anchor.bin k ≤ r.length+1290) :
    deg E z = k ∧ ∃ W : List (Fin t), W.Nodup ∧ W ⊆ s ∧
        (∀ i ∈ W, Through T G z i) ∧ Anchor.bin k ≤ W.length + 1410 := by
  let W := keep r (Through T G z)
  have nw : W.Nodup := List.filter_sublist.nodup nd
  have part : W ⊆ r := List.filter_sublist.subset
  have sw : W ⊆ s := fun _ h => sub (part h)
  have on : ∀ i ∈ W, Through T G z i := fun _ h => (kept.mp h).2
  have total := omit_len nd nw part
  have left := P.through hs nw sw on
  have right := C.outside J P hs (omit_nd W nd) (fun _ h => sub (omitted.mp h).1)
    (fun _ h => live _ (omitted.mp h).1)
    (fun _ h g => (omitted.mp h).2 (kept.mpr ⟨(omitted.mp h).1,g⟩))
  have outer := Nat.le_trans right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ C.rest))
  have zero := no_deficit hk C.size C.square (by omega)
  subst q
  have e := C.size
  have min := C.refine J P
  simp only [Nat.add_zero,Nat.zero_add,Nat.mul_zero] at min right e
  exact ⟨e,W,nw,sw,on,by omega⟩

end Erasure.Star

#print axioms Erasure.Star.no_deficit
#print axioms Erasure.Star.Chief.dense
