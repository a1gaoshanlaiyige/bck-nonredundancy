import StarThermal

/-!
# The second large degree

The third-largest degree is at most the second and the two together
are at most q+10. Remove both leading vertices before applying the
incidence bound. A short component improves that bound by two more
units; a long one allows a tighter affine trim instead.
-/

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

variable {X F W B : List (Fin n)} {i : Fin t} {q : Nat}

variable {r : List (Fin t)}


open P1.Trace

theorem bound_pair (nd : V.Nodup) (pos : ∀ v ∈ V, 0 < deg E v)
    (cap : ∀ v ∈ V, deg E v ≤ d) (P : Pool T G E) (off : z ∉ V) (out : x ∉ V) (ne : z ≠ x) :
    ∃ r, 2*tally V (price E) ≤ d*r ∧ r + V.length + deg E z + deg E x ≤ 3*E.length := by
  let f := fun v => deg E v - 1
  have nz := List.nodup_cons.mpr ⟨show z ∉ x::V by simp [ne,off], List.nodup_cons.mpr ⟨out,nd⟩⟩
  have bound := sum_incidence P (List.Subset.refl _) nz
  rw [tally_cons,tally_cons] at bound
  refine ⟨tally V f,?_,?_⟩
  · rw [←tally_scale,←tally_scale]
    apply tally_mono
    intro v h
    have e := Nat.mul_le_mul_right (f v) (cap v h)
    have eq : f v + 1 = deg E v := by have := pos _ h; unfold f;omega
    have cost : 2*price E v = deg E v * f v := by
      have q := bin_eq (deg E v)
      have w := congrArg (fun r => deg E v*r) eq
      unfold price
      grind
    exact cost ▸ e
  have eq : tally V (fun a => f a + 1) ≤ tally V (deg E) :=
    tally_mono fun a h => by have := pos _ h; unfold f; omega
  rw [tally_plus,tally_const,Nat.mul_one] at eq
  omega


theorem Tight.dual (Z : Tight T G k) (J : Giant T U G k) (P : Pool T G E)
    (C : Chief G E k z q) {a : Nat} (budget : 3*E.length+3 ≤ G.length+k+a) :
    ∃ d : Nat, 1 ≤ d ∧ d ≤ q+4 ∧
      2*tally G (price E) ≤ 2*price E z + d*(d-1) + min d (q+10-d)*(q+a+1-d) := by
  let V := without G [z]
  let Y := keep V fun v => deg E v = 0
  let W := without V Y
  have nv : V.Nodup := omit_nd _ J.conn.nd
  have ny : Y.Nodup := List.filter_sublist.nodup nv
  have sy : Y ⊆ V := List.filter_sublist.subset
  have idle : Y.length ≤ 2 := by
    apply disjoint_charge Y [false,true] (fun v b => ∀ i, T.w i v = b) ny
    · intro v h
      obtain ⟨b,hb⟩ := isolate_fixed J P (omitted.mp (sy h)).1 (kept.mp h).2
      exact ⟨b,by cases b <;> simp,hb⟩
    exact fun v hv w hw _ e f => P.sep v (omitted.mp (sy hv)).1 w (omitted.mp (sy hw)).1
      (fun i => (e i).trans (f i).symm)
  have zero : tally Y (price E) ≤ tally Y (fun _ => 0) :=
    tally_mono fun v h => by rw [price,(kept.mp h).2]; decide
  rw [tally_const,Nat.mul_zero] at zero
  have pos (v) (h : v ∈ W) : 0 < deg E v := by
    obtain ⟨inV,notY⟩ := omitted.mp h
    exact Nat.pos_of_ne_zero fun eq => notY (kept.mpr ⟨inV,eq⟩)
  have side (v) (h : v ∈ W) : v ∈ G ∧ v ≠ z := by
    simpa using omitted.mp (omitted.mp h).1

  have n1 : 1 + V.length = G.length :=
    omit_len J.conn.nd (V:=[z]) (by simp) (by simp [C.root])
  have n2 : Y.length + W.length = V.length := omit_len nv ny sy
  have tail : tally V (price E) ≤ tally Y (price E) + tally W (price E) :=
    tally_partition nv _
  have main : tally G (price E) ≤ tally [z] (price E) + tally V (price E) :=
    tally_partition J.conn.nd _
  rw [tally_cons,tally_nil] at main
  have nw : W.Nodup := omit_nd _ nv
  have len := (Z.scale J).1
  have hk := J.threshold
  obtain ⟨x,hx,big⟩ := maximum_of W (deg E) (by omega)
  let R := without W [x]
  let u := deg E x
  let v := min u (q+10-u)
  have h₁ : 1 ≤ u := pos _ hx
  have h₂ : u ≤ q + 4 := C.second J P (side _ hx).1 (side _ hx).2
  have n3 : 1 + R.length = W.length := omit_len nw (V:=[x]) (by simp) (by simp [hx])
  have rsub : R ⊆ W := omit_sub _ _
  have nx (y) (hy : y ∈ R) : y ≠ x := fun eq => (omitted.mp hy).2 (List.mem_singleton.mpr eq)
  have eq := C.size
  have cap (y) (hy : y ∈ R) : deg E y ≤ v := by
    obtain ⟨h,ne⟩ := side _ (rsub hy)
    obtain ⟨p,d⟩ := side _ hx
    have g := J.tally_degree P (H:=[y,x,z]) (by simp [nx y hy,ne,d]) (by simp [h,p,C.root])
    rw [tally_cons,tally_cons,tally_cons,tally_nil,show Anchor.bin [y,x,z].length = 3 by simp;decide] at g
    exact Nat.le_min.mpr ⟨big _ (rsub hy),by unfold u;omega⟩
  obtain ⟨r,hi,cut⟩ := bound_pair (V:=R) (omit_nd _ nw)
    (fun y hy => pos _ (rsub hy)) cap P (z:=z) (x:=x)
    (fun h => (side _ (rsub h)).2 rfl) (fun h => nx _ h rfl) (side _ hx).2.symm
  have fee := Nat.mul_le_mul_left v (show r ≤ q+a+1-u by unfold u;omega)
  have pay : tally W (price E) ≤ tally [x] (price E) + tally R (price E) :=
    tally_partition nw _
  rw [tally_cons,tally_nil] at pay
  have usd : 2*price E x = u*(u-1) := by
    have c := bin_eq u
    have d := congrArg (fun z => u*z) (show u-1+1=u by omega)
    change 2*Anchor.bin u = _
    grind
  refine ⟨u,h₁,h₂,?_⟩
  change 2*tally G (price E) ≤ 2*price E z + u*(u-1) + v*(q+a+1-u)
  omega

end Erasure.Star
#print axioms Erasure.Star.Tight.excess
#print axioms Erasure.Star.Tight.dual
