import StarRigidity

/-!
# Exact ordinary private families for four erasures, with arbitrary mixtures

The same Fin n labels are used at all eight positions of every row,
allowing repetitions. Each row has its own prescribed mode. The private
witness must reject that constraint and accept *every* other constraint.
There is no assumption on what rejected word it reads. In particular
this does not give the extremal sizes for prescribed relative violations.

For n = 2k+1+h with h in {0,1} and k ≥ 2834 the first k choose 2 + h
constraints are always possible. One additional constraint is possible
exactly when at most h+1 rows are in mode P1. No stability assumption
is made: the frame is extracted below from a near-saturating family.
-/

namespace Erasure.Star

variable {n k h t : Nat} {m : Fin t → Mode}

theorem Table.stability (T : Table n t m) (hk : 2834 ≤ k)
    (budget : n ≤ 2*k+1+h) (small : h ≤ 1) (large : Anchor.bin k ≤ t) :
    Nonempty (Frame T k h) := by
  obtain ⟨U,u⟩ := T.reps
  have hn : n ≤ 2*k+2 := by omega
  obtain ⟨G,sub,sh,con,c⟩ := u.giant (by omega) hn large
  have J : Giant T U G k := ⟨u,hn,large,by omega,sub,sh,con,c⟩
  obtain ⟨s,r,_,hs,nr,sr,live,near⟩ := J.wedges
  obtain ⟨E,P⟩ := J.pool
  obtain ⟨z,q,chief⟩ := J.chief P hs nr sr live near
  obtain ⟨eq,W,nw,sw,on,rich⟩ := chief.dense J P hk hs nr sr live near
  have pick : Nonempty (Indexing T G E z k) := eq ▸ P.index z
  obtain ⟨I⟩ := pick
  obtain ⟨pack,agree⟩ := I.packing P (by omega) nw sw on
  apply pack.frame hs budget small (M := 1410) _ hk
  rw [agree]
  exact rich

theorem exact_private (m : Fin t → Mode) (hk : 2834 ≤ k)
    (size : n = 2*k+1+h) (small : h ≤ 1) :
    Private n t m ↔ t ≤ Anchor.bin k+h ∨ t = Anchor.bin k+h+1 ∧ countP1 m ≤ h+1 := by
  refine private_iff m (by omega) (by omega) ?_
  intro large family
  obtain ⟨T⟩ := table_iff.mp family
  exact ⟨T,T.stability hk (by omega) small large⟩

theorem exact_all (m : Fin t → Mode) (hn : 5669 ≤ n) :
    let k := (n-1)/2
    let h := (n-1)%2
    Private n t m ↔ t ≤ Anchor.bin k+h ∨ t = Anchor.bin k+h+1 ∧ countP1 m ≤ h+1 :=
  exact_private m (by omega) (by omega) (by omega)

end Erasure.Star

#print axioms Erasure.Star.Table.stability
#print axioms Erasure.Star.exact_private
#print axioms Erasure.Star.exact_all
