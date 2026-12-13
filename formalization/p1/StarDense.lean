import StarAssembly

/-!
# Dense signed wedges give a frame

A packing is a list of retained witnesses with an unordered pair of
arms assigned to each. Its only structural hypothesis is the actual
private product at those two arms, with the signs permitted to depend
on the individual witness. Counting ordered pairs pays twice for each
packed witness, once for each diagonal, and at least once for every
arm missing a neighbour.
-/

namespace Erasure.Star
open Latin P1.Spread

variable {n t k h : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {F : Fan T k}

theorem filter_split {A : Type} (l : List A) (p : A → Bool) :
    (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih => cases e : p a <;> simp [List.filter,e] <;> omega

theorem bin_eq (k : Nat) : 2 * Anchor.bin k + k = k*k := by
  have he : 2 ∣ k*(k-1) := by
    rcases (show k = 2*(k/2) ∨ k-1 = 2*(k/2) by omega) with he|he
    · exact ⟨k/2*(k-1),by rw [← Nat.mul_assoc,← he]⟩
    · exact ⟨k/2*k,by rw [← Nat.mul_assoc,← he,Nat.mul_comm]⟩
  unfold Anchor.bin
  rw [Nat.mul_div_cancel' he,Nat.mul_sub,Nat.mul_one]
  have hk : k ≤ k*k := by
    by_cases h : k = 0
    · simp [h]
    exact Nat.le_mul_of_pos_right k (by omega)
  omega

theorem in_square (i j : Fin k) :
    (i,j) ∈ Anchor.box (List.finRange k) (List.finRange k) :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩

structure Packing (F : Fan T k) (s : List (Fin t)) where
  rows : List (Fin t)
  nd : rows.Nodup
  sub : rows ⊆ s
  left : Fin t → Fin k
  right : Fin t → Fin k
  ne : ∀ r ∈ rows, left r ≠ right r
  edge : ∀ r ∈ rows, F.Edge (left r) (right r) r

namespace Packing
variable (P : Packing F s)

def hit (i j : Fin k) (r : Fin t) := r ∈ P.rows ∧
    ((P.left r = i ∧ P.right r = j) ∨ (P.left r = j ∧ P.right r = i))

variable {P : Packing F s} {i j l : Fin k} {r : Fin t}

theorem flip (h : P.hit i j r) : P.hit j i r := ⟨h.1,h.2.symm⟩

theorem diff (h : P.hit i j r) : i ≠ j := by
  have := P.ne r h.1
  rcases h.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem apart (h : P.hit i j r) (g : P.hit i l r) : j = l := by
  rcases h.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind [hit]

theorem ticket (h : P.hit i j r) : r ∈ s ∧ F.Edge i j r := by
  refine ⟨P.sub h.1,?_⟩
  rcases h.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact P.edge r h.1
  obtain ⟨a,b,e⟩ := P.edge r h.1
  exact ⟨b,a,e.flip⟩

variable (P : Packing F s)

def full (j : Fin k) := ∀ i, j ≠ i → ∃ r, P.hit i j r

theorem full_count (hs : Sparse T s) :
    ∃ clean : List (Fin k), clean.Nodup ∧
      (∀ j ∈ clean, P.full j) ∧
      2 * P.rows.length + k ≤ 2 * Anchor.bin k + clean.length ∧
      P.rows.length ≤ Anchor.bin k := by
  classical
  let R := List.finRange k
  let L := Anchor.box R R
  let used (a : Fin k × Fin k) := decide (∃ r, P.hit a.1 a.2 r)
  let pos := L.filter used
  let neg := L.filter (fun a => !used a)
  have total : pos.length + neg.length = k*k := by
    rw [show pos.length + neg.length = _ from filter_split L used]
    simp [L,R,Anchor.box_size]
  have pos_cost : 2 * P.rows.length ≤ pos.length := by
    let up (a : Fin k × Fin k) := decide (a.1 < a.2)
    have each (b : Bool) :
        P.rows.length ≤ (pos.filter (fun a => up a == b)).length := by
      apply disjoint_charge _ _ (fun r a => P.hit a.1 a.2 r) P.nd
      · intro r hr
        have e : P.hit (P.left r) (P.right r) r := ⟨hr,.inl ⟨rfl,rfl⟩⟩
        have point {i j} (hi : P.hit i j r) (hu : decide (i < j) = b) :
            ∃ a ∈ pos.filter (fun a => up a == b), P.hit a.1 a.2 r := by
          exact ⟨(i,j),List.mem_filter.mpr
            ⟨List.mem_filter.mpr ⟨in_square i j,decide_eq_true ⟨r,hi⟩⟩,by simp [up,hu]⟩,hi⟩
        have ne := P.ne _ hr
        by_cases h : P.left r < P.right r
        · cases b
          · exact point (flip e) (by simp [show ¬P.right r < P.left r by omega])
          exact point e (by simp [h])
        cases b
        · exact point e (by simp [h])
        exact point (flip e) (by simp [show P.right r < P.left r by omega])
      intro i _ j _ a hi hj
      exact F.unique hs (ticket hi).1 (ticket hi).2 (ticket hj).2
    have a := each true
    have b := each false
    simp only [beq_true,beq_false] at a b
    change P.rows.length ≤ (pos.filter up).length at a
    have := filter_split pos up
    omega
  let clean := R.filter (fun i => decide (P.full i))
  let dirty := R.filter (fun i => !decide (P.full i))
  have split : clean.length + dirty.length = k := by
    rw [show clean.length + dirty.length = _ from filter_split R (fun i => decide (P.full i))]
    simp [R]
  have nd : R.Nodup := P1.Ordered.indices k
  have neg_cost : k + dirty.length ≤ neg.length := by
    let same (a : Fin k × Fin k) := decide (a.1 = a.2)
    have diag : R.length ≤ (neg.filter same).length := by
      apply disjoint_charge _ _ (fun i a => i = a.2) nd
      · intro i _
        have miss : ¬∃ r, P.hit i i r := fun ⟨_,e⟩ => diff e rfl
        exact ⟨(i,i),List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨in_square i i,by simp [used,miss]⟩,by simp [same]⟩,rfl⟩
      intro _ _ _ _ _ h₁ h₂
      exact h₁.trans h₂.symm
    have dirt : dirty.length ≤ (neg.filter (fun a => !same a)).length := by
      apply disjoint_charge _ _ (fun i a => i = a.2) (List.filter_sublist.nodup nd)
      · intro j hj
        have bad : ¬ P.full j := by simpa using (List.mem_filter.mp hj).2
        unfold full at bad
        simp only [Classical.not_forall] at bad
        obtain ⟨i,hji,miss⟩ := bad
        exact ⟨(i,j),List.mem_filter.mpr
          ⟨List.mem_filter.mpr ⟨in_square i j,by simp [used,miss]⟩,by simp [same,Ne.symm hji]⟩,rfl⟩
      intro _ _ _ _ _ h₁ h₂
      exact h₁.trans h₂.symm
    have := filter_split neg same
    simp only [R,List.length_finRange] at diag
    omega
  have := bin_eq k
  refine ⟨clean,List.filter_sublist.nodup nd,?_,by omega,by omega⟩
  intro i hi
  exact of_decide_eq_true (List.mem_filter.mp hi).2

/-- In particular, k−2M clean arms remain if at most M pairs are
    missing. The centre and extra bits are global columns. -/
theorem frame (hs : Sparse T s) (budget : n ≤ 2*k+1+h) (small : h ≤ 1)
    {M : Nat} (near : Anchor.bin k ≤ P.rows.length + M)
    (hk : 2*M + 14 ≤ k) :
    Nonempty (Frame T k h) := by
  obtain ⟨clean,nd,full,hc,_⟩ := P.full_count hs
  let N : Net F s :=
    { hit := P.hit
      flip := flip
      diff := diff
      apart := apart
      edge := ticket
      clean := clean
      nd := nd
      many := by omega
      full := full }
  exact N.frame hs budget small

end Packing
end Erasure.Star

#print axioms Erasure.Star.Packing.full_count
#print axioms Erasure.Star.Packing.frame
