import PrivateThorn

/-!
# At most one unmatched column

For a large table on at most eight representatives, seven specified
columns suffice after at most one witness is deleted. When there is
a collision, the discarded test has to be linear and forces the
outside column to be affine on the remaining rows. Thus four-row
parallelograms on the specified columns lift to full ones.
-/

namespace Erasure.Star
open Latin P1.Spread
variable {n t : Nat} {m : Fin t → Mode} {T : Table n t m}
    {U V L : List (Fin n)} {i j h k : Fin t} {x y a b z d e : Fin n}

namespace Board
private theorem both_avoid (u : Reps T U) (sub : U ⊆ L ++ [a])
    (p : ∀ v ∈ L, T.w h v = T.w k v) (ne : h ≠ k) :
    ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U,
    one (T.w h x) (T.w h y) (T.w h z) → one (T.w k x) (T.w k y) (T.w k z) →
    x ∈ L ∧ y ∈ L ∧ z ∈ L := by
  have bit : T.w h a ≠ T.w k a := by
    intro e
    refine ne (u.track (fun v hv => ?_))
    rcases List.mem_append.mp (sub hv) with hl | ha
    · exact p v hl
    rwa [List.mem_singleton.mp ha]
  intro x hx y hy z hz o o'
  have test (v) (hv : v ∈ U) :
      (v ∈ L ∧ (T.w h v).toNat = (T.w k v).toNat) ∨
      ((T.w h v).toNat = (T.w h a).toNat ∧ (T.w k v).toNat = (T.w k a).toNat) := by
    rcases List.mem_append.mp (sub hv) with hl|ha
    · exact .inl ⟨hl,congrArg Bool.toNat (p _ hl)⟩
    rw [List.mem_singleton.mp ha]
    exact .inr ⟨rfl,rfl⟩
  have d : (T.w h a).toNat ≠ (T.w k a).toNat := by
    cases e : T.w h a <;> cases f : T.w k a <;> simp [e,f] at bit ⊢
  have ox := test x hx
  have oy := test y hy
  have oz := test z hz
  unfold one at o o'
  rcases ox with ⟨lm,eq⟩|oᵥ <;> rcases oy with ⟨ln,en⟩|oᵥ <;> rcases oz with ⟨lo,eo⟩|oᵥ
  · exact ⟨lm,ln,lo⟩
  all_goals omega

private theorem erase_inj (u : Reps T U) (sub : U ⊆ L ++ [a])
    (p : ∀ v ∈ L, T.w i v = T.w j v) (ne : j ≠ i)
    (hi : h ≠ i) (ki : k ≠ i) (q : ∀ v ∈ L, T.w h v = T.w k v) : h = k := by
  apply Classical.byContradiction
  intro neq
  have avoid := both_avoid u sub q neq
  rcases u.row i with ⟨x,hx,y,hy,z,hz,o⟩|g
  · obtain ⟨lx,ly,lz⟩ := avoid _ hx _ hy _ hz ((o h).mpr hi) ((o k).mpr ki)
    have all := (o j).mpr ne
    rw [←p _ lx,←p _ ly,←p _ lz] at all
    exact (o i).mp all rfl
  obtain ⟨g⟩ := g
  have lr := (avoid _ g.memX _ g.memA _ g.memR (g.top h) (g.top k)).2.2
  have lu := (avoid _ g.memB _ g.memY _ g.memU (g.bottom h) (g.bottom k)).2.2
  have both := (g.spot i).mpr rfl
  rw [p _ lr,p _ lu] at both
  exact ne ((g.spot j).mp both)

def Parallel (T : Table n t m) (i j h k : Fin t) (v : Fin n) :=
  (T.w i v).toNat + (T.w j v).toNat = (T.w h v).toNat + (T.w k v).toNat

structure Trimmed (T : Table n t m) (U L : List (Fin n)) (s : List (Fin t)) : Prop where
  nd : s.Nodup
  large : 8 ≤ s.length
  inject : ∀ i ∈ s, ∀ j ∈ s, (∀ v ∈ L, T.w i v = T.w j v) → i = j
  safe : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Triple T x y z → x ∈ L ∧ y ∈ L ∧ z ∈ L
  lift : ∀ i ∈ s, ∀ j ∈ s, ∀ h ∈ s, ∀ k ∈ s, (∀ v ∈ L, Parallel T i j h k v) →
    ∀ v ∈ U, Parallel T i j h k v

variable {s : List (Fin t)}
private theorem trim_collision (u : Reps T U) (ht : 9 ≤ t)
    (sub : U ⊆ L ++ [a]) (p : ∀ v ∈ L, T.w i v = T.w j v) (ne : j ≠ i) :
    ∃ s, Trimmed T U L s := by
  let s := (List.finRange t).erase i
  have avoid : ∀ v ∈ s, v ≠ i := by
    intro v hv h
    subst v
    exact (P1.Ordered.indices t).not_mem_erase hv
  have safe : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Triple T x y z → x ∈ L ∧ y ∈ L ∧ z ∈ L :=
    fun x hx y hy z hz l => both_avoid u sub p (Ne.symm ne) x hx y hy z hz (l i) (l j)
  refine ⟨s,(P1.Ordered.indices t).erase i,?_,fun h hh k hk =>
    erase_inj u sub p ne (avoid _ hh) (avoid _ hk),safe,?_⟩
  · unfold s
    rw [List.length_erase_of_mem (List.mem_finRange i),List.length_finRange]
    omega
  intro r hr k hk c hc d hd clean v hv
  rcases List.mem_append.mp (sub hv) with f|f
  · exact clean v f
  rw [List.mem_singleton.mp f]
  rcases u.row i with ⟨x,hx,y,hy,z,hz,l⟩|hg
  · apply Classical.byContradiction
    intro fail
    have good (x) (hx : x ∈ U) : (x ∈ L ∧ Parallel T r k c d x) ∨ x = a := by
      rcases List.mem_append.mp (sub hx) with f|f
      · exact Or.inl ⟨f,clean x f⟩
      exact Or.inr (List.mem_singleton.mp f)
    have all := (l j).mpr ne
    have cr := (l r).mpr (avoid _ hr)
    have ck := (l k).mpr (avoid _ hk)
    have cc := (l c).mpr (avoid _ hc)
    have cd := (l d).mpr (avoid _ hd)
    unfold one at cr ck cc cd
    rcases good x hx with ⟨lx,rx⟩|rfl <;> rcases good y hy with ⟨ly,ry⟩|rfl <;>
      rcases good z hz with ⟨lz,rz⟩|rfl
    · rw [←p _ lx,←p _ ly,←p _ lz] at all
      exact (l i).mp all rfl
    all_goals unfold Parallel at *; omega
  obtain ⟨g⟩ := hg
  have lr := (safe _ g.memX _ g.memA _ g.memR g.top).2.2
  have lu := (safe _ g.memB _ g.memY _ g.memU g.bottom).2.2
  have both := (g.spot i).mpr rfl
  rw [p _ lr,p _ lu] at both
  exact False.elim (ne ((g.spot j).mp both))

theorem truncate (u : Reps T U) (hn : n ≤ 8) (ht : 8 ≤ t) (many : n < t)
    (ln : L.length = 7) (nd : L.Nodup) (sub : L ⊆ U)
    (bound : (∀ i j, (∀ v ∈ L, T.w i v = T.w j v) → i = j) → t ≤ 8) :
    ∃ s, Trimmed T U L s := by
  have nums := omit_len u.nd nd sub
  have cover := omit_cover U L
  have small := u.col_bound
  cases h : without U L with
  | nil =>
    rw [h,List.append_nil] at cover
    refine ⟨List.finRange t,P1.Ordered.indices t,?_,fun _ _ _ _ eq =>
      u.track fun v hv => eq _ (cover hv),?_,?_⟩
    · simpa using ht
    · exact fun _ hx _ hy _ hz _ => ⟨cover hx,cover hy,cover hz⟩
    exact fun _ _ _ _ _ _ _ _ p _ hv => p _ (cover hv)
  | cons a l =>
    rw [h,List.length_cons] at nums
    have emp : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [h,emp] at cover
    by_cases ex : ∃ i j, j ≠ i ∧ ∀ v ∈ L, T.w i v = T.w j v
    · obtain ⟨i,j,ne,p⟩ := ex
      exact trim_collision u (by omega) cover p ne
    have q := bound (fun i j eq => Classical.byContradiction fun ne => ex ⟨i,j,Ne.symm ne,eq⟩)
    omega

theorem Trimmed.quadrangle (c : Trimmed T U L s)
    (hi : i ∈ s) (hj : j ∈ s) (hh : h ∈ s) (hk : k ∈ s)
    (ne : j ≠ i) (nh : h ≠ i) (nk : k ≠ i)
    (p : ∀ v ∈ L, Parallel T i j h k v) (u : Reps T U) : Nonempty (Grid T U i) := by
  rcases u.row i with ⟨x,hx,y,hy,z,hz,o⟩|hg
  · have q := c.lift i hi j hj h hh k hk p
    have ex := q x hx
    have ey := q y hy
    have ez := q z hz
    have a := (o j).mpr ne
    have b := (o h).mpr nh
    have d := (o k).mpr nk
    exfalso
    apply (o i).mp _ rfl
    unfold Parallel at ex ey ez
    unfold one at *
    omega
  exact hg

end Board
end Erasure.Star

#print axioms Erasure.Star.Board.truncate
#print axioms Erasure.Star.Board.Trimmed.quadrangle
