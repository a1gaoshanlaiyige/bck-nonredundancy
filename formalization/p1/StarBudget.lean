import StarTop

/-!
# Counting the low and high witnesses

This is an abstract bound when the witnesses are interpolated by a
single affine chart with a compatible top, outside a short exception
list. We count pairs directly by their positions in a list, without
assuming that test indices are distinct modulo their outputs.
-/

namespace Erasure.Star
open P1 (Eight evaluate)
open P1.Spread Anchor
variable {A : Type} {n k t h : Nat}

private def strictPairs : List A → List (A × A)
  | [] => []
  | x::l => (l.map fun y => (x,y)) ++ strictPairs l

private theorem strictPairs_length (r : List A) :
    2*(strictPairs r).length + r.length = r.length^2 := by
  induction r with
  | nil => rfl
  | cons x l ih =>
    rw [strictPairs,List.length_append,List.length_map,List.length_cons]
    grind

private theorem strictPairs_mem {x y : A} {l : List A}
    (hx : x ∈ l) (hy : y ∈ l) (hn : x ≠ y) :
    (x,y) ∈ strictPairs l ∨ (y,x) ∈ strictPairs l := by
  induction l with
  | nil => simp at hx
  | cons a r ih =>
    rw [strictPairs]
    rcases List.mem_cons.mp hx with ha | hr
    · subst x
      have h := (List.mem_cons.mp hy).resolve_left (Ne.symm hn)
      exact Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,h,rfl⟩)))
    rcases List.mem_cons.mp hy with ha | hs
    · subst y
      exact Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,hr,rfl⟩)))
    exact (ih hr hs).imp (fun h => List.mem_append.mpr (Or.inr h))
      (fun h => List.mem_append.mpr (Or.inr h))

theorem size_of_subset {l r : List A} (nd : l.Nodup) (s : l ⊆ r) :
    l.length ≤ r.length :=
  disjoint_charge l r Eq nd (fun i hi => ⟨i,s hi,rfl⟩)
    (fun _ _ _ _ _ e f => e.trans f.symm)

/-- A private list with its complete table of witnesses. -/
structure Table (n t : Nat) (m : Fin t → Mode) where
  c : Fin t → Eight (Fin n)
  w : Fin t → Fin n → Bool
  law : ∀ i j, accepts (m j) (evaluate (w i) (c j)) ↔ j ≠ i

variable {m : Fin t → Mode}

def Table.Pass (T : Table n t m) (r : Fin n → Bool) : Prop :=
  ∀ i, accepts (m i) (evaluate r (T.c i))

theorem Table.private_list (T : Table n t m) : Private n t m :=
  ⟨T.c,fun i => ⟨T.w i,T.law i⟩⟩

theorem table_iff : Private n t m ↔ Nonempty (Table n t m) := by
  refine ⟨?_,fun ⟨T⟩ => T.private_list⟩
  rintro ⟨f,h⟩
  exact ⟨f,fun i => Classical.choose (h i),fun i => Classical.choose_spec (h i)⟩

theorem Table.unique (T : Table n t m) {i j} (he : T.w i = T.w j) : i = j := by
  apply Classical.byContradiction
  intro hn
  have hp := (T.law j i).mpr hn
  rw [← he] at hp
  exact (T.law i i).mp hp rfl

structure Chart (T : Table n t m) (k h : Nat) where
  skip : List (Fin t)
  cost : skip.length ≤ h
  top : Fin t → Bool
  I : Fin t → List (Fin k)
  O : Fin n → Bool
  S : Fin k → Fin n → Bool
  pass : T.Pass O
  singles : ∀ a, T.Pass (S a)
  low : ∀ i, i ∉ skip → top i = false → Interp (I i) O S (T.w i)
  high : ∀ i, i ∉ skip → top i = true → TopLaw O S (T.w i)
  same : ∀ i j, i ∉ skip → j ∉ skip → top i = true → top j = true → T.w i = T.w j

namespace Chart

variable {T : Table n t m}

theorem pair_bound (C : Chart T k h)
    (L : List (Fin t)) (nd : L.Nodup)
    (low : ∀ i ∈ L, i ∉ C.skip ∧ C.top i = false) :
    L.length ≤ bin k := by
  have hw (i) (hi : i ∈ L) := C.low i (low i hi).1 (low i hi).2
  let dots := strictPairs (List.finRange k)
  let R := fun i (p : Fin k × Fin k) =>
    ∀ j ∈ L, p.1 ∈ C.I j ∧ p.2 ∈ C.I j ↔ i = j
  have lift : ∀ i ∈ L, ∃ p ∈ dots, R i p := by
    intro i hi
    obtain ⟨a,ha,b,hb,ne,pr⟩ :=
      locate (hw i hi) (C.pass i) (fun u => C.singles u i)
        (fun e => (T.law i i).mp e rfl)
    have main : R i (a,b) := by
      intro j hj
      constructor
      · rintro ⟨h₁,h₂⟩
        exact Classical.byContradiction (fun hn => pr.fire (hw j hj) h₁ h₂ ((T.law j i).mpr hn))
      · rintro rfl
        exact ⟨ha,hb⟩
    rcases strictPairs_mem (List.mem_finRange a) (List.mem_finRange b) ne with h₁|h₂
    · exact ⟨_,h₁,main⟩
    exact ⟨_,h₂,fun j hj => and_comm.trans (main j hj)⟩
  have inj : ∀ i ∈ L, ∀ j ∈ L, ∀ p, R i p → R j p → i = j := by
    intro i hi j _ p h₁ h₂
    exact ((h₂ i hi).mp ((h₁ i hi).mpr rfl)).symm
  have bound := disjoint_charge L dots R nd lift inj
  have size := strictPairs_length (List.finRange k)
  rw [List.length_finRange,Nat.pow_two] at size
  unfold dots at bound
  rw [bin,Nat.mul_sub,Nat.mul_one]
  omega

private theorem p1 {a : Mode} (ha : isP1 a = true) (v : P1.Word) :
    accepts a v ↔ P1.P v := by
  rcases a with ⟨e,r⟩
  cases e <;> cases r <;> simp [isP1,accepts] at ha ⊢

theorem upper (C : Chart T k h) :
    t ≤ bin k+h ∨ t = bin k+h+1 ∧ countP1 m ≤ h+1 := by
  let L := keep (List.finRange t) (fun i => i ∉ C.skip ∧ C.top i = false)
  let H := keep (List.finRange t) (fun i => i ∉ C.skip ∧ C.top i = true)
  have main : List.finRange t ⊆ L ++ (H ++ C.skip) := by
    intro i hi
    by_cases he : i ∈ C.skip
    · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr he)))
    cases hq : C.top i
    · exact List.mem_append.mpr (Or.inl (kept.mpr ⟨hi,he,hq⟩))
    exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (kept.mpr ⟨hi,he,hq⟩))))
  have lt := size_of_subset (P1.Ordered.indices t) main
  rw [List.length_finRange,List.length_append,List.length_append] at lt
  have lb := C.pair_bound L ((P1.Ordered.indices t).sublist List.filter_sublist)
    (fun _ hi => (kept.mp hi).2)
  have head : H.length ≤ 1 := by
    suffices H.length ≤ [()].length from this
    apply disjoint_charge H [()] (fun _ _ => True)
      ((P1.Ordered.indices t).sublist List.filter_sublist) (fun _ _ => ⟨(),by simp,trivial⟩)
    intro i hi j hj _ _ _
    obtain ⟨_,hi,qi⟩ := kept.mp hi
    obtain ⟨_,hj,qj⟩ := kept.mp hj
    exact T.unique (C.same i j hi hj qi qj)
  have budget := C.cost
  by_cases small : t ≤ bin k+h
  · exact Or.inl small
  refine Or.inr ⟨by omega,?_⟩
  let r := H.get ⟨0,by omega⟩
  have hr : r ∈ H := H.get_mem _
  have law := C.high r (kept.mp hr).2.1 (kept.mp hr).2.2
  let A := (List.finRange t).filter (fun i => isP1 (m i))
  have only : A ⊆ H ++ C.skip := by
    intro i hi
    obtain ⟨hi,forced⟩ := List.mem_filter.mp hi
    rcases List.mem_append.mp (main hi) with hl|done
    · obtain ⟨_,u,q⟩ := kept.mp hl
      have ir : i ≠ r := by
        intro e
        rw [e,(kept.mp hr).2.2] at q
        contradiction
      have barrier := top_barrier (c := T.c i) law (C.low i u q)
        ((p1 forced _).mp (C.pass i)) (fun j => (p1 forced _).mp (C.singles j i))
        ((p1 forced _).mp ((T.law r i).mpr ir))
      exact False.elim ((T.law i i).mp ((p1 forced _).mpr barrier) rfl)
    exact done
  have paid := size_of_subset ((P1.Ordered.indices t).sublist List.filter_sublist) only
  rw [List.length_append] at paid
  unfold countP1
  omega

end Chart
end Erasure.Star

#print axioms Erasure.Star.Chart.pair_bound
#print axioms Erasure.Star.Chart.upper
