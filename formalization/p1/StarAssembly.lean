import StarTickets

/-!
# Reading a star from clean wedges

A private product may use either end of each arm. Clean wedges and
affine sparsity force all signs and certify the distinctness of the
2k+1 labels. Only the number of actual labels, not the number of
different witness columns, is charged against n.
-/

namespace Erasure.Star
open Latin

variable {n t k h : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {F : Fan T k}

theorem distinct_map {A D : Type} {f : A → D} {r : List A}
    (nd : r.Nodup) (inj : ∀ a b, f a = f b → a = b) : (r.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (inj _ _ e)) nd)

def Arm.all (k : Nat) : List (Arm k) :=
  .centre :: ((List.finRange k).map .onBit ++ (List.finRange k).map .offBit)

theorem Arm.nd (k : Nat) : (Arm.all k).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨by simp, List.nodup_append.mpr
    ⟨distinct_map (P1.Ordered.indices k) (fun i j h => by simpa using h),
     distinct_map (P1.Ordered.indices k) (fun i j h => by simpa using h),?_⟩⟩
  intro _ hi _ hj
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hj
  simp

theorem Arm.len (k : Nat) : (Arm.all k).length = 2*k+1 := by
  simp [Arm.all,Nat.two_mul]

namespace Net
variable (N : Net F s)

noncomputable def label : Arm k → Fin n
  | .centre => F.z
  | .onBit i => N.oriented i
  | .offBit i => F.endp i (!(N.sign i))

theorem lookup (a : Arm k) (r : Fin t) :
    T.w r (N.label a) = a.val (T.w r F.z) (N.flags r) := by
  cases a with
  | centre => rfl
  | onBit i =>
    change T.w r (N.oriented i) = (!T.w r F.z && T.w r (N.oriented i))
    cases h : T.w r (N.oriented i)
    · simp
    have z' := (F.line_at i _).blocked h
    simp [z']
  | offBit i =>
    have h := F.line_at i (N.sign i) r
    unfold one at h
    change T.w r (F.endp i (!(N.sign i))) =
      (!T.w r F.z && !T.w r (F.endp i (N.sign i)))
    cases hz : T.w r F.z <;>
      cases hp : T.w r (F.endp i (N.sign i)) <;>
      cases hq : T.w r (F.endp i (!(N.sign i))) <;>
      simp [hp,hq,hz] at h ⊢


theorem origin_two (hs : Sparse T s) (i j : Fin k) :
    ∃ r, T.w r F.z = false ∧ N.flags r i = false ∧ N.flags r j = false := by
  obtain ⟨p,hp,hpi,hpj,_⟩ := N.fresh i j j
  obtain ⟨q,hq,hqi,hqj,hqp⟩ := N.fresh i j p
  obtain ⟨r,hz,hr⟩ := N.clean_pair hs hq hqp
  exact ⟨r,hz,by simp [hr,both,Ne.symm hpi,Ne.symm hqi],
    by simp [hr,both,Ne.symm hpj,Ne.symm hqj]⟩

theorem one_two (hs : Sparse T s) (i j : Fin k) (e : i ≠ j) :
    ∃ r, T.w r F.z = false ∧ N.flags r i = true ∧ N.flags r j = false := by
  obtain ⟨p,hp,hpi,hpj,_⟩ := N.fresh i j j
  obtain ⟨r,hz,hr⟩ := N.clean_pair hs hp hpi
  exact ⟨r,hz,by simp [hr,both],by simp [hr,both,Ne.symm e,Ne.symm hpj]⟩

theorem injective (hs : Sparse T s) (a b : Arm k) (he : N.label a = N.label b) :
    a = b := by
  have heq (r) (hz : T.w r F.z=false) :
      a.val false (N.flags r) = b.val false (N.flags r) := by
    have h := congrArg (T.w r) he
    rw [N.lookup,N.lookup,hz] at h
    exact h
  have on (i : Fin k) : ∃ r, T.w r F.z = false ∧ N.flags r i = true := by
    obtain ⟨p,_,hpi,_⟩ := N.fresh i i i
    obtain ⟨r,hz,hr,_⟩ := N.one_two hs i p (Ne.symm hpi)
    exact ⟨r,hz,hr⟩
  cases a <;> cases b
  · rfl
  · rename_i i
    obtain ⟨r,hz,hr⟩ := on i
    specialize heq r hz
    simp [Arm.val,hr] at heq
  · rename_i i
    obtain ⟨r,hz,hr,_⟩ := N.origin_two hs i i
    specialize heq r hz
    simp [Arm.val,hr] at heq
  · rename_i i
    obtain ⟨r,hz,hr⟩ := on i
    specialize heq r hz
    simp [Arm.val,hr] at heq
  · rename_i i j
    by_cases e : i = j
    · rw [e]
    obtain ⟨r,hz,hr,hj⟩ := N.one_two hs i j e
    specialize heq r hz
    simp [Arm.val,hr,hj] at heq
  · rename_i i j
    obtain ⟨r,hz,hr,hj⟩ := N.origin_two hs i j
    specialize heq r hz
    simp [Arm.val,hr,hj] at heq
  · rename_i i
    obtain ⟨r,hz,hr,_⟩ := N.origin_two hs i i
    specialize heq r hz
    simp [Arm.val,hr] at heq
  · rename_i i j
    obtain ⟨r,hz,hr,hj⟩ := N.origin_two hs i j
    specialize heq r hz
    simp [Arm.val,hr,hj] at heq
  · rename_i i j
    by_cases e : i = j
    · rw [e]
    obtain ⟨r,hz,hr,hj⟩ := N.one_two hs i j e
    specialize heq r hz
    simp [Arm.val,hr,hj] at heq
include N in
/-- At most one physical label is left once all arm labels have
    been identified. The exceptional signal is chosen independently
    of the row requesting its value. -/
theorem frame (hs : Sparse T s) (budget : n ≤ 2*k+1+h) (small : h ≤ 1) :
    Nonempty (Frame T k h) := by
  let L := (Arm.all k).map N.label
  have nd : L.Nodup := distinct_map (Arm.nd k) (N.injective hs)
  have length : L.length = 2*k+1 := by simp [L,Arm.len]
  have sub (l : List (Fin n)) : l ⊆ List.finRange n := fun x _ => List.mem_finRange x
  have extra : ∃ e : Fin t → Bool, ∀ x ∉ L, 1 ≤ h ∧ ∀ i, T.w i x = e i := by
    by_cases ex : ∃ x, x ∉ L
    · obtain ⟨x,hx⟩ := ex
      have nd' : (x::L).Nodup := List.nodup_cons.mpr ⟨hx,nd⟩
      have c := size_of_subset nd' (sub _)
      simp only [List.length_cons,length,List.length_finRange] at c
      refine ⟨fun i => T.w i x,fun y hy => ⟨by omega,?_⟩⟩
      by_cases e : y = x
      · simp [e]
      have nd'' : (y::x::L).Nodup := List.nodup_cons.mpr ⟨by simp [e,hy],nd'⟩
      have d := size_of_subset nd'' (sub _)
      simp only [List.length_cons,length,List.length_finRange] at d
      omega
    exact ⟨fun _ => false,fun x hx => False.elim (ex ⟨x,hx⟩)⟩
  obtain ⟨e,he⟩ := extra
  have tagged (x : Fin n) : ∃ tag : Tag k, (tag = none → 1 ≤ h) ∧
      ∀ i, T.w i x = project tag (T.w i F.z) (N.flags i) (e i) := by
    by_cases hx : x ∈ L
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      exact ⟨some a,by simp,N.lookup a⟩
    exact ⟨none,fun _ => (he x hx).1,(he x hx).2⟩
  exact ⟨{
    tag := fun x => Classical.choose (tagged x)
    pay := fun x => (Classical.choose_spec (tagged x)).1
    z := fun i => T.w i F.z
    bits := N.flags
    e := e
    word := fun i _ x _ => (Classical.choose_spec (tagged x)).2 i
    clean := N.clean
    distinct := N.nd
    many := N.many
    complete := fun _ hj _ hji => N.clean_pair hs hj hji }⟩

end Net
end Erasure.Star

#print axioms Erasure.Star.Net.injective
#print axioms Erasure.Star.Net.frame
