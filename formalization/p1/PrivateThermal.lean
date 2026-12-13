import StarDual

/-!
# Exact private families from 81 variables

All four modes may be mixed and entries may repeat. For a nonfull
leading star its deficit is at least 7. Above 27 the first degree
moment suffices; in the intervening range the second moment gives
a 21-by-31 triangular table of scalar inequalities checked by the
kernel. No enumeration of families is involved.
-/

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

variable {X F W B : List (Fin n)} {i : Fin t} {q : Nat}

variable {r : List (Fin t)}


open P1.Trace

set_option maxHeartbeats 1500000 in
private theorem table :
    ∀ q : Fin 28, ∀ d : Fin 32, 7 ≤ q.val → 1 ≤ d.val → d.val ≤ q.val+4 →
      let base := q.val*q.val+q.val+d.val*(d.val-1)
      let m := min d.val (q.val+10-d.val)
      base + m * (q.val+25+1-d.val) + 236 < 80*q.val ∧
      base + m * (q.val+23+1-d.val) + 248 < 80*q.val := by
  decide

theorem Table.stability_40 (T : Table n t m) {h : Nat} (hk : 40 ≤ k)
    (budget : n ≤ 2*k+1+h) (small : h ≤ 1) (large : Anchor.bin k < t) :
    Nonempty (Frame T k h) := by
  obtain ⟨U,u⟩ := T.reps
  have hn : n ≤ 2*k+2 := by omega
  obtain ⟨G,sub,sh,con,c⟩ := u.giant (by omega) hn (Nat.le_of_lt large)
  have J : Giant T U G k := ⟨u,hn,Nat.le_of_lt large,by omega,sub,sh,con,c⟩
  obtain ⟨E,P⟩ := J.pool
  obtain ⟨s,r,_,hs,nr,sr,live,near⟩ := J.wedges
  obtain ⟨z,q,C,mx⟩ := J.leader P hs nr sr live near
  by_cases zero : q=0
  · subst q
    exact C.focus J P budget small large
  have six := C.six J P (by omega)
  have eq := C.size
  have Z := J.tight P large (fun v hv => by have := mx v hv;omega)

  have seven := Z.seven J P C six
  have sq : deg E z * deg E z + 2*(k*q) = k*k + q*q := by rw [←eq]; grind
  have ub := bin_eq k
  have vb : 2*price E z + deg E z = deg E z * deg E z := bin_eq _
  obtain ⟨v,nv,loss,hv⟩ := J.trim
  have top := Z.thermal J P hv nv loss
  have lo := Nat.mul_le_mul_right q hk
  by_cases big : 28 ≤ q
  · have a := Z.moment J P C mx
    have pay := Nat.mul_le_mul_right (q+28) (Nat.min_le_left (deg E z) (q+4))
    have w := Nat.mul_le_mul_left (deg E z) big
    have g := Nat.mul_le_mul_left q big
    have f : k*q = deg E z * q + q*q := by rw [←eq,Nat.add_mul]
    rw [Nat.mul_add (deg E z)] at pay
    omega
  have e := Z.excess J P
  have tab (d : Nat) (p : 1 ≤ d) (a : d ≤ q+4) :=
    table ⟨q,by omega⟩ ⟨d,by omega⟩ seven p a
  by_cases full : 2*k ≤ G.length
  · obtain ⟨v,nv,loss,hv⟩ := J.thin full
    have pay := Z.thermal J P hv nv loss
    obtain ⟨d,li,hi,fee⟩ := Z.dual J P C e.1
    have bound := (tab d li hi).1
    simp only at bound
    omega
  obtain ⟨d,li,hi,fee⟩ := Z.dual J P C (e.2 (by omega))
  have bound := (tab d li hi).2
  simp only at bound
  omega

theorem exact_private_40 (m : Fin t → Mode) {h : Nat} (hk : 40 ≤ k)
    (size : n = 2*k+1+h) (small : h ≤ 1) :
    Private n t m ↔ t ≤ Anchor.bin k+h ∨ t = Anchor.bin k+h+1 ∧ countP1 m ≤ h+1 := by
  refine ⟨?_,attain m (by omega) (by omega)⟩
  intro family
  by_cases short : t ≤ Anchor.bin k
  · exact .inl (by omega)
  obtain ⟨T⟩ := table_iff.mp family
  obtain ⟨F⟩ := T.stability_40 hk (by omega) small (by omega)
  exact F.upper

theorem exact_all_81 (m : Fin t → Mode) (hn : 81 ≤ n) :
    let k := (n-1)/2
    let h := (n-1)%2
    Private n t m ↔ t ≤ Anchor.bin k+h ∨ t = Anchor.bin k+h+1 ∧ countP1 m ≤ h+1 :=
  exact_private_40 m (by omega) (by omega) (by omega)

end Erasure.Star

#print axioms Erasure.Star.Table.stability_40
#print axioms Erasure.Star.exact_all_81
