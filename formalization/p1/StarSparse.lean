import StarGiant

/-!
# Trimming short affine failures

Each deletion makes the tangent space strictly smaller. We exhibit
the lost pivot rather than assuming the existence of a rank function.
At most five deletions, of at most three rows apiece, are possible.
-/

namespace Erasure.Star
open P1.Trace Forest

variable {n t k : Nat} {m : Fin t → Mode} {T : Star.Table n t m}
  {s r : List (Fin t)} {U G D : List (Fin n)}

theorem Reps.total_zero (u : Reps T U) {f} (hf : Space T s f) (hz : Zero U f) :
    f = fun _ => 0 := by
  funext x
  obtain ⟨y,hy,he⟩ := u.cover x
  exact (hf.twin he).trans (hz _ hy)

theorem ChartOn.pivot (h : ChartOn T s U D) (u : Reps T U)
    (sub : r ⊆ s) (loss : ∃ f, Space T s f ∧ ¬ Space T r f) :
    ∃ p ∈ D, ChartOn T r U (D.erase p) := by
  apply Classical.byContradiction
  intro none
  have active (p) (hp : p ∈ D) :
      ∃ f, Space T r f ∧ f p ≠ 0 ∧ ∀ x ∈ D, x ≠ p → f x = 0 := by
    apply Classical.byContradiction
    intro hd
    apply none
    refine ⟨p,hp,?_⟩
    intro f hf hz
    apply h f (hf.restrict sub)
    have prev : ∀ x ∈ D, x ≠ p → f x = 0 :=
      fun x hx hn => hz x ((List.mem_erase_of_ne hn).mpr hx)
    intro x hx
    by_cases eq : x = p
    · subst x
      exact Classical.byContradiction (fun hn => hd ⟨f,hf,hn,prev⟩)
    exact prev x hx eq
  have step (l : List (Fin n)) (hl : l ⊆ D) :
      ∃ f, Space T s f ∧ ¬ Space T r f ∧ Zero l f := by
    induction l with
    | nil =>
      obtain ⟨f,hf,hn⟩ := loss
      exact ⟨f,hf,hn,by simp [Forest.Zero]⟩
    | cons p l ih =>
      obtain ⟨f,hf,hn,hz⟩ := ih (fun _ hx => hl (List.mem_cons_of_mem _ hx))
      obtain ⟨g,hg,hp,hg'⟩ := active p (hl List.mem_cons_self)
      refine ⟨axpy f g (-(f p/g p)), (space_closed T s).2 _ _ _ hf (hg.restrict sub),
        fails_add (space_closed T r) _ _ _ hn hg,?_⟩
      intro x hx
      by_cases hx' : x = p
      · subst x
        unfold axpy
        rw [Rat.neg_mul,Rat.div_mul_cancel hp,Rat.add_neg_cancel]
      simp only [axpy,hg' x (hl hx) hx',Rat.mul_zero,Rat.add_zero]
      exact hz _ ((List.mem_cons.mp hx).resolve_left hx')
  obtain ⟨f,hf,hn,hz⟩ := step D (List.Subset.refl _)
  have e := u.total_zero hf (h _ hf hz)
  rw [e] at hn
  exact hn (space_closed T r).1

theorem sparse_fail (hs : s.Nodup) (big : 3 < s.length) (bad : ¬ Sparse T s) :
    ∃ r : List (Fin t), r.Nodup ∧ r ⊆ s ∧ s.length ≤ r.length + 3 ∧
      ∃ f, Space T s f ∧ ¬ Space T r f := by
  apply Classical.byContradiction
  intro none
  apply bad
  have all {p : (Fin n → Rat) → Rat} {d : Rat}
      (hp : Hom p) (ban : List (Fin t)) (short : ban.length ≤ 3)
      (hh : ∀ j ∈ s, j ∉ ban → p (row T j) = d) :
      ∀ i ∈ s, p (row T i) = d := by
    let r := without s ban
    have cap := size_of_subset hs (omit_cover s ban)
    rw [List.length_append] at cap
    change s.length ≤ ban.length + r.length at cap
    have in_r : Holds T r p d := fun j hj =>
      hh _ (omitted.mp hj).1 (omitted.mp hj).2
    obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos (show 0 < r.length by omega)
    intro i hi
    apply Classical.byContradiction
    intro wrong
    refine none ⟨r,omit_nd _ hs,omit_sub _ _,by omega,_,
      Space.diff hi ((omitted.mp hj).1) T,?_⟩
    intro f
    have e := f p d hp in_r
    rw [hp,in_r j hj] at e
    grind
  constructor
  · intro x ban short ok i hi
    have hp : Hom (fun f : Fin n → Rat => f x) := fun _ _ _ => rfl
    have h := all (d := 0) hp ban short
      (fun j hj off => by simp [row,bit,ok j hj off]) i hi
    cases hx : T.w i x <;> simp [row,bit,hx] at h ⊢ <;> grind
  intro x a b ban short ok i hi
  exact (total_one x a b T i).mp (all (total_hom x a b) ban short
    (fun j hj off => (total_one x a b T j).mpr (ok j hj off)) _ hi)

namespace Giant
variable (J : Giant T U G k)
include J

theorem full_rank (nd : s.Nodup) (loss : t ≤ s.length+30)
    (h : ChartOn T s U D) (sub : D ⊆ U) : k ≤ D.length+1 := by
  have cap := Form.Cost.bound J.reps (Form.price U h sub) nd
  apply Classical.byContradiction
  intro hn
  have hk := J.threshold
  have ht := J.large
  have limit := Anchor.bin_mono (show D.length+1 ≤ k-1 by omega)
  have e := Anchor.bin_add (k-1) 1
  rw [show k-1+1=k by omega,show Anchor.bin 1 = 0 by decide,Nat.mul_one] at e
  omega

theorem initial : ∃ D : List (Fin n), D ⊆ U ∧ ChartOn T (List.finRange t) U D ∧
    D.length ≤ k+4 := by
  obtain ⟨D,sub,h,c⟩ := J.conn.chart (List.finRange t)
  refine ⟨D ++ without U G,?_,?_,?_⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (fun h => J.sub (sub h))
      (fun h => (omitted.mp h).1)
  · intro f hf hz x hx
    obtain ⟨h₁,h₂⟩ := zero_append.mp hz
    exact (List.mem_append.mp (omit_cover U G hx)).elim
      (h _ hf h₁ x) (h₂ x)
  have len := omit_len J.reps.nd J.conn.nd J.sub
  have size := J.left
  have rem := J.refined.2
  rw [List.length_append]
  omega

theorem trim_step {s : List (Fin t)} {D : List (Fin n)}
    (nd : s.Nodup) (sub : D ⊆ U) (h : ChartOn T s U D)
    (loss : t ≤ s.length+18)
    (inv : t + 3*D.length ≤ s.length + 3*(k+4)) :
    ∃ r : List (Fin t), r.Nodup ∧ t ≤ r.length + 15 ∧ Sparse T r := by
  have cap := J.full_rank nd (by omega) h sub
  have here : t ≤ s.length + 15 := by omega
  by_cases good : Sparse T s
  · exact ⟨s,nd,here,good⟩
  have ht := Nat.le_trans (Anchor.bin_mono J.threshold) J.large
  rw [show Anchor.bin 125 = 7750 by decide] at ht
  obtain ⟨r,nd',inside,cost,drop⟩ := sparse_fail nd (by omega) good
  obtain ⟨p,hp,h'⟩ := h.pivot J.reps inside drop
  have cut := List.length_erase_of_mem hp
  have pos := List.length_pos_of_mem hp
  exact trim_step nd' (List.erase_subset.trans sub) h' (by omega) (by omega)
termination_by D.length
decreasing_by omega

theorem trim : ∃ s : List (Fin t), s.Nodup ∧ t ≤ s.length + 15 ∧ Sparse T s := by
  obtain ⟨D,sub,h,c⟩ := J.initial
  exact J.trim_step (P1.Ordered.indices t) sub h (by simp) (by rw [List.length_finRange]; omega)

end Giant
end Erasure.Star

#print axioms Erasure.Star.ChartOn.pivot
#print axioms Erasure.Star.Giant.trim
