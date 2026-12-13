import StarSplitMoment

/-!
# Ordinary private families: the 251 threshold

Combine the rectangular cost for small deficits with the joint
degree moment for larger deficits. The remaining 23-row allowance
at deficit zero consists of 15 rows removed by sparse trimming and
at most 8 from the active part outside the star.
-/

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}


theorem cross_nat {a b x y : Nat} (u : a ≤ x) (v : b ≤ y) :
    x*b + a*y ≤ x*y + a*b := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le u
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le v
  grind

theorem vanish {b q g : Nat} (hk : 125 ≤ k) (size : b + q = k)
    (short : 2*(k*q) ≤ 13*(q*q)+39*q+46)
    (small : d ≤ b) (off : d ≤ q+4) (low : g ≤ b) (both : d+g ≤ q+10)
    (bill : 2*(k*q) ≤ q*q + 30*q + 1621 + g*(q+6) + d*(q+46)) :
    q = 0 := by
  have lowq := Nat.mul_le_mul_right q hk
  have highq : 2*(k*q) = 2*(b*q)+2*(q*q) := by rw [←size,Nat.add_mul,Nat.mul_add]
  have ne : q = 0 ∨ 17 ≤ q := by
    by_cases h : q = 1
    · subst q
      simp at short
      omega
    by_cases h' : 2 ≤ q ∧ q ≤ 16
    · have c := cross_nat h'.1 h'.2
      omega
    omega
  rcases ne with e|large
  · exact e
  have pair := Nat.mul_le_mul_right (q+6) both
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_add q] at pair
  have pay : d*(q+46) = d*(q+6)+40*d := by grind
  have mid : 66 ≤ q := by
    apply Classical.byContradiction
    intro smallq
    have c := cross_nat large (show q ≤ 65 by omega)
    omega
  by_cases h : 46 ≤ b
  · have c := cross_nat h mid
    omega
  have a := Nat.mul_le_mul_right (q+6) low
  have r := Nat.mul_le_mul_right (q+46) small
  rw [Nat.mul_add b] at a r
  have sq := Nat.mul_le_mul_right q (show 80 ≤ q by omega)
  omega

theorem Giant.active_star_125 (hk : 125 ≤ k) (J : Giant T U G k) (P : Pool T G E) :
    ∃ z, deg E z = k ∧ ∃ s W : List (Fin t), Sparse T s ∧ W.Nodup ∧ W ⊆ s ∧
      (∀ i ∈ W, Through T G z i) ∧ Anchor.bin k ≤ W.length + 23 := by
  obtain ⟨s,r,_,hs,nr,sr,live,near⟩ := J.wedges
  obtain ⟨z,q,C,mx⟩ := J.leader P hs nr sr live near
  obtain ⟨v,nv,loss,hv⟩ := J.trim
  obtain ⟨nw,sw,on,fee,small⟩ := C.shortfall J P hv nv loss
  obtain ⟨d,g,b,c,f,sum,cap⟩ := C.moment J P mx
  have zero := vanish hk C.size small b c f sum cap
  have e := C.size
  subst q
  simp only [Nat.add_zero,Nat.mul_zero] at e fee
  exact ⟨z,e,v,_,hv,nw,sw,on,by omega⟩

variable {h : Nat}

theorem Table.stability_125 (T : Table n t m) (hk : 125 ≤ k)
    (budget : n ≤ 2*k+1+h) (small : h ≤ 1) (large : Anchor.bin k ≤ t) :
    Nonempty (Frame T k h) := by
  obtain ⟨U,u⟩ := T.reps
  have hn : n ≤ 2*k+2 := by omega
  obtain ⟨G,sub,sh,con,c⟩ := u.giant (by omega) hn large
  have J : Giant T U G k := ⟨u,hn,large,by omega,sub,sh,con,c⟩
  obtain ⟨E,P⟩ := J.pool
  obtain ⟨z,eq,s,W,hs,nw,sw,on,rich⟩ := J.active_star_125 hk P
  have pick : Nonempty (Indexing T G E z k) := eq ▸ P.index z
  obtain ⟨I⟩ := pick
  obtain ⟨pack,agree⟩ := I.packing P (by omega) nw sw on
  apply pack.frame hs budget small (M := 23) _ (by omega)
  rw [agree]
  exact rich

theorem exact_private_125 (m : Fin t → Mode) (hk : 125 ≤ k)
    (size : n = 2*k+1+h) (small : h ≤ 1) :
    Private n t m ↔ t ≤ Anchor.bin k+h ∨ t = Anchor.bin k+h+1 ∧ countP1 m ≤ h+1 := by
  refine private_iff m (by omega) (by omega) ?_
  intro large family
  obtain ⟨T⟩ := table_iff.mp family
  exact ⟨T,T.stability_125 hk (by omega) small large⟩

theorem exact_all_251 (m : Fin t → Mode) (hn : 251 ≤ n) :
    let k := (n-1)/2
    let h := (n-1)%2
    Private n t m ↔ t ≤ Anchor.bin k+h ∨ t = Anchor.bin k+h+1 ∧ countP1 m ≤ h+1 :=
  exact_private_125 m (by omega) (by omega) (by omega)

end Erasure.Star

#print axioms Erasure.Star.Table.stability_125
#print axioms Erasure.Star.exact_private_125
#print axioms Erasure.Star.exact_all_251
