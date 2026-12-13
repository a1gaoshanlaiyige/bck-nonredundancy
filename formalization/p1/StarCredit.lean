import StarTouch
import PrivateThreshold

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

variable {X F W B : List (Fin n)} {i : Fin t} {q : Nat}

variable {r : List (Fin t)}

theorem Chief.credit (J : Giant T U G k) (P : Pool T G E) (C : Chief G E k z q)
    (hs : Sparse T s) (nd : r.Nodup) (sub : r ⊆ s)
    (miss : ∀ i ∈ r, ¬Through T G z i) :
    2*r.length ≤ 8*(q*q)+24*q+10 := by
  obtain ⟨I⟩ := P.index z
  let A := z::I.leaves
  let R := without U A
  let W := without G I.leaves
  let O := without U G
  have zero : Active T G E z W W := Active.start P C.root I J.conn.nd
  obtain ⟨V,F,L,_,incl,ready,fee⟩ := zero.fill J P
  let B := z::without F W
  have bill : r.length ≤ Anchor.bin (R.length+1) + R.length * B.length := by
    apply Form.rectangle (V := V ++ O) nd
      (fun i h => L.closePay J P I ready hs (sub h) (miss i h))
    intro f hf hz
    obtain ⟨r₀,b₀⟩ := zero_append.mp hz
    have clear : Zero F f := by
      intro x hx
      by_cases old : x ∈ W
      · by_cases eq : x = z
        · exact b₀ x (List.mem_cons.mpr (.inl eq))
        obtain ⟨seen,off⟩ := omitted.mp old
        exact r₀ x (omitted.mpr ⟨J.sub seen,fun a => off ((List.mem_cons.mp a).resolve_left eq)⟩)
      exact b₀ _ (List.mem_cons_of_mem _ (omitted.mpr ⟨hx,old⟩))
    refine zero_append.mpr ⟨L.ex.chart _ hf clear,?_⟩
    intro x hx
    obtain ⟨seen,off⟩ := omitted.mp hx
    exact r₀ x (omitted.mpr ⟨seen,fun h => off ((I.expose P C.root).sub h)⟩)
  have small : R.length ≤ 2*q+1 := by
    have e := I.expose P C.root
    have a := omit_len J.reps.nd e.nd (e.sub.trans J.sub)
    have b := J.left
    have c := C.size
    rw [List.length_cons,I.len] at a
    unfold R A
    omega
  have extra : B.length ≤ q+4 := by
    have a := omit_len L.nd zero.nd incl
    have b := omit_len J.conn.nd (I.nd P) (show I.leaves ⊆ G from
      fun x h => ((I.adj P).mp h).mem P)
    have c := J.size
    have d := C.size
    rw [I.len] at b
    change 2 * deg E z + W.length = G.length at b
    unfold B
    rw [List.length_cons]
    omega
  have a := Anchor.bin_mono (Nat.add_le_add_right small 1)
  have b := Nat.mul_le_mul small extra
  have v := bin_eq (2*q+1+1)
  rw [show (2*q+1+1)*(2*q+1+1) = 4*(q*q)+8*q+4 by grind] at v
  rw [show (2*q+1)*(q+4) = 2*(q*q)+9*q+4 by grind] at b
  omega

theorem Chief.deficit (J : Giant T U G k) (P : Pool T G E) (C : Chief G E k z q)
    (hs : Sparse T s) (nd : s.Nodup) (loss : t ≤ s.length + 15) :
    let W := keep s (Through T G z)
    W.Nodup ∧ W ⊆ s ∧ (∀ i ∈ W, Through T G z i) ∧
      2*Anchor.bin k ≤ 2*W.length + 8*(q*q)+24*q+40 ∧
      2*(k*q) ≤ 9*(q*q)+25*q+40 := by
  intro W
  have nw : W.Nodup := List.filter_sublist.nodup nd
  have part : W ⊆ s := List.filter_sublist.subset
  have on : ∀ i ∈ W, Through T G z i := fun _ h => (kept.mp h).2
  have pay := C.credit J P hs (omit_nd W nd) (omit_sub _ _)
    (fun i h g => (omitted.mp h).2 (kept.mpr ⟨(omitted.mp h).1,g⟩))
  have total := omit_len nd nw part
  have left := P.through hs nw part on
  have a := J.large
  have e := C.size
  have b := bin_eq k
  have d := bin_eq (deg E z)
  have eq : deg E z * deg E z + 2*(k*q) = k*k + q*q := by rw [←e]; grind
  exact ⟨nw,part,on,by omega,by omega⟩

theorem Giant.trim_dense_step (J : Giant T U G k) {s : List (Fin t)} {D : List (Fin n)}
    (nd : s.Nodup) (sub : D ⊆ U) (h : ChartOn T s U D)
    (loss : t ≤ s.length+12)
    (inv : t + 3*D.length ≤ s.length + 3*(k+2)) :
    ∃ r : List (Fin t), r.Nodup ∧ t ≤ r.length + 9 ∧ Sparse T r := by
  have cap := J.full_rank nd (by omega) h sub
  have here : t ≤ s.length + 9 := by omega
  by_cases good : Sparse T s
  · exact ⟨s,nd,here,good⟩
  have ht := Nat.le_trans (Anchor.bin_mono J.threshold) J.large
  rw [show Anchor.bin 40 = 780 by decide] at ht
  obtain ⟨r,nd',inside,cost,drop⟩ := sparse_fail nd (by omega) good
  obtain ⟨p,hp,h'⟩ := h.pivot J.reps inside drop
  have cut := List.length_erase_of_mem hp
  have pos := List.length_pos_of_mem hp
  exact J.trim_dense_step nd' (List.erase_subset.trans sub) h' (by omega) (by omega)
termination_by D.length
decreasing_by omega

theorem Chief.last_trim (J : Giant T U G k) (P : Pool T G E) (C : Chief G E k z 0) :
    ∃ s : List (Fin t), s.Nodup ∧ t ≤ s.length + 9 ∧ Sparse T s := by
  obtain ⟨I⟩ := P.index z
  let A := z::I.leaves
  let D := I.basis ++ without U A
  have h := I.expose P C.root
  have u : A ⊆ U := h.sub.trans J.sub
  have sub : D ⊆ U := fun x hx => (List.mem_append.mp hx).elim
    (fun q => u (h.inside q)) (fun q => (omitted.mp q).1)
  have chart : ChartOn T (List.finRange t) U D := by
    intro f hf hz x hx
    obtain ⟨p,q⟩ := zero_append.mp hz
    exact (List.mem_append.mp (omit_cover U A hx)).elim (h.chart f hf p x) (q x)
  have cap := omit_len J.reps.nd h.nd u
  have len := J.left
  have eq := C.size
  change A.length + (without U A).length = _ at cap
  have la : A.length = 2 * deg E z + 1 := by simp [A,I.len]
  have ld : D.length = deg E z + 1 + (without U A).length := by simp [D,Indexing.basis]; omega
  exact J.trim_dense_step (P1.Ordered.indices t) sub chart (by simp)
    (by rw [List.length_finRange]; omega)

theorem Chief.focus (J : Giant T U G k) (P : Pool T G E) (C : Chief G E k z 0)
    {h : Nat} (budget : n ≤ 2*k+1+h) (small : h ≤ 1) (large : Anchor.bin k < t) :
    Nonempty (Frame T k h) := by
  obtain ⟨v,nv,loss,hv⟩ := C.last_trim J P
  let W := keep v (Through T G z)
  have nw : W.Nodup := List.filter_sublist.nodup nv
  have part : W ⊆ v := List.filter_sublist.subset
  have on : ∀ i ∈ W, Through T G z i := fun _ h => (kept.mp h).2
  have fee := C.credit J P hv (omit_nd W nv) (omit_sub _ _)
    (fun i h g => (omitted.mp h).2 (kept.mpr ⟨(omitted.mp h).1,g⟩))
  have total := omit_len nv nw part
  have eq : deg E z = k := by simpa using C.size
  have pick : Nonempty (Indexing T G E z k) := eq ▸ P.index z
  obtain ⟨I⟩ := pick
  obtain ⟨pack,agree⟩ := I.packing P (by have := J.threshold; omega) nw part on
  apply pack.frame hv budget small (M := 13) _ (by have := J.threshold; omega)
  rw [agree]
  omega

theorem Chief.six (J : Giant T U G k) (P : Pool T G E) (C : Chief G E k z q)
    (pos : 0 < q) : 6 ≤ q := by
  obtain ⟨s,nd,loss,hs⟩ := J.trim
  obtain ⟨_,_,_,_,pay⟩ := C.deficit J P hs nd loss
  have cap := Nat.mul_le_mul_right q J.threshold
  apply Classical.byContradiction
  intro no
  have cut := cross_nat pos (show q ≤ 5 by omega)
  omega

end Erasure.Star
#print axioms Erasure.Star.Chief.focus
#print axioms Erasure.Star.Chief.six
