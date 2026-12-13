import StarIncident

/-!
# Lowering the threshold for mixed ordinary private families

No change of predicate or of conclusion. Charge the two products of
an exceptional grid separately and use the second-degree estimate
on the marked vertices of the forest. The clean-arm threshold is now
2(15+120)+14 = 284 rather than 2(1290+120)+14.
-/

namespace Erasure.Star
variable {n k h t : Nat} {m : Fin t → Mode}

theorem Table.stability_284 (T : Table n t m) (hk : 284 ≤ k)
    (budget : n ≤ 2*k+1+h) (small : h ≤ 1) (large : Anchor.bin k ≤ t) :
    Nonempty (Frame T k h) := by
  obtain ⟨U,u⟩ := T.reps
  have hn : n ≤ 2*k+2 := by omega
  obtain ⟨G,sub,sh,con,c⟩ := u.giant (by omega) hn large
  have J : Giant T U G k := ⟨u,hn,large,by omega,sub,sh,con,c⟩
  obtain ⟨E,P⟩ := J.pool
  obtain ⟨z,eq,s,W,hs,nw,sw,on,rich⟩ := J.full_star P hk
  have pick : Nonempty (Indexing T G E z k) := eq ▸ P.index z
  obtain ⟨I⟩ := pick
  obtain ⟨pack,agree⟩ := I.packing P (by omega) nw sw on
  apply pack.frame hs budget small (M := 135) _ hk
  rw [agree]
  exact rich

theorem exact_private_284 (m : Fin t → Mode) (hk : 284 ≤ k)
    (size : n = 2*k+1+h) (small : h ≤ 1) :
    Private n t m ↔ t ≤ Anchor.bin k+h ∨ t = Anchor.bin k+h+1 ∧ countP1 m ≤ h+1 := by
  refine private_iff m (by omega) (by omega) ?_
  intro large family
  obtain ⟨T⟩ := table_iff.mp family
  exact ⟨T,T.stability_284 hk (by omega) small large⟩

theorem exact_all_569 (m : Fin t → Mode) (hn : 569 ≤ n) :
    let k := (n-1)/2
    let h := (n-1)%2
    Private n t m ↔ t ≤ Anchor.bin k+h ∨ t = Anchor.bin k+h+1 ∧ countP1 m ≤ h+1 :=
  exact_private_284 m (by omega) (by omega) (by omega)

end Erasure.Star

#print axioms Erasure.Star.Table.stability_284
#print axioms Erasure.Star.exact_private_284
#print axioms Erasure.Star.exact_all_569
