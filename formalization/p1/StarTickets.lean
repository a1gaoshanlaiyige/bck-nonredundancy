import StarFrame

/-!
# Sparse affine failures and coherent private products

No rank assumption occurs in this step. The retained rows only need
two elementary consequences of affine sparsity: a bit and a violation
of an exact-one equation cannot be supported on one to three rows.
A "spot" is a product that is one on exactly the specified witness.
-/

namespace Erasure.Star
open Latin

variable {n t k h : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {i j r : Fin t} {x y z a b : Fin n}

/-- A line on the original (untrimmed) table. -/
def Triple (T : Table n t m) (z a b : Fin n) :=
  ∀ i, one (T.w i z) (T.w i a) (T.w i b)

/-- Isolating a witness on the *whole* private table. -/
def Spot (T : Table n t m) (i : Fin t) (x y : Fin n) :=
  ∀ j, T.w j x = true ∧ T.w j y = true ↔ j = i

theorem Spot.flip (e : Spot T i x y) : Spot T i y x := by
  intro r
  rw [and_comm]
  exact e r

theorem Spot.only (e : Spot T i x y) (f : Spot T j x y) : i = j :=
  (f _).mp ((e _).mpr rfl)

theorem Triple.flip (e : Triple T z a b) : Triple T z b a := by
  intro i
  have h := e i
  unfold one at *
  omega

theorem Triple.rotate (e : Triple T z a b) : Triple T a b z := by
  intro i
  have h := e i
  unfold one at *
  omega

theorem Triple.blocked (e : Triple T z a b) (f : T.w i a = true) : T.w i z = false := by
  have h := e i
  rw [f] at h
  cases hv : T.w i z <;> simp [hv,one] at h ⊢ <;> omega

theorem Triple.other (e : Triple T z a b)
    (hz : T.w i z = false) (ha : T.w i a = false) : T.w i b = true := by
  have q := e i
  cases hb : T.w i b <;> simp [hz,ha,hb,one] at q ⊢

structure Sparse (T : Table n t m) (s : List (Fin t)) : Prop where
  bit : ∀ (x : Fin n) (ban : List (Fin t)), ban.length ≤ 3 →
    (∀ i ∈ s, i ∉ ban → T.w i x = false) → ∀ i ∈ s, T.w i x = false
  line : ∀ (z a b : Fin n) (ban : List (Fin t)), ban.length ≤ 3 →
    (∀ i ∈ s, i ∉ ban → one (T.w i z) (T.w i a) (T.w i b)) →
      ∀ i ∈ s, one (T.w i z) (T.w i a) (T.w i b)

private theorem reduce_pair : ∀ z x x' y y' : Bool,
    one z x x' → one z y y' → ¬(x = true ∧ y = true) →
      (¬(x = true ∧ y' = true) → x = false) ∧
      (¬(x' = true ∧ y = true) → y = false) ∧
      (¬(x' = true ∧ y' = true) → one z x y) := by
  unfold one
  decide

/-- If an occupied pair is read with either sign on each of its two
    arms, it cannot vanish outside two rows *other than* its witness. -/
theorem Sparse.force (hs : Sparse T s) (hi : i ∈ s) (sp : Spot T i x y)
    (l : Triple T z x a) (q : Triple T z y b)
    {c d : Fin n} (hc : c = x ∨ c = a) (hd : d = y ∨ d = b)
    {ban : List (Fin t)} (short : ban.length ≤ 2)
    (few : ∀ j ∈ s, j ∉ ban → ¬(T.w j c = true ∧ T.w j d = true)) :
    i ∈ ban := by
  have on := (sp i).mpr rfl
  have hlen : (i::ban).length ≤ 3 := by rw [List.length_cons]; omega
  have data (j) (hj : j ∈ s) (off : j ∉ i::ban) := by
    have f : ¬(T.w j x = true ∧ T.w j y = true) :=
      fun e => off (List.mem_cons.mpr (.inl ((sp j).mp e)))
    exact And.intro (reduce_pair _ _ _ _ _ (l j) (q j) f)
      (few j hj (fun e => off (List.mem_cons_of_mem _ e)))
  rcases hc with rfl|rfl <;> rcases hd with rfl|rfl
  · exact Classical.byContradiction fun e => few _ hi e on
  · have g := hs.bit c _ hlen (fun j hj off =>
      (data j hj off).1.1 (data j hj off).2) _ hi
    simp [g] at on
  · have g := hs.bit d _ hlen (fun j hj off =>
      (data j hj off).1.2.1 (data j hj off).2) _ hi
    simp [g] at on
  · have g := hs.line z x y _ hlen (fun j hj off =>
      (data j hj off).1.2.2 (data j hj off).2) _ hi
    simp [one,on.1,on.2] at g

/-- At a fixed centre z, order and orient the labels of each arm
    arbitrarily. Signs here merely select one end of each arm. -/
structure Fan (T : Table n t m) (k : Nat) where
  z : Fin n
  endp : Fin k → Bool → Fin n
  line : ∀ i, Triple T z (endp i false) (endp i true)

namespace Fan
variable (F : Fan T k)

theorem line_at (i : Fin k) (a : Bool) :
    Triple T F.z (F.endp i a) (F.endp i (!a)) := by
  cases a
  · exact F.line _
  exact (F.line _).flip

def Edge (F : Fan T k) (i j : Fin k) (r : Fin t) :=
  ∃ a b, Spot T r (F.endp i a) (F.endp j b)

theorem either (i : Fin k) (a b : Bool) :
    F.endp i b = F.endp i a ∨ F.endp i b = F.endp i (!a) := by
  cases a <;> cases b <;> simp

theorem unique (hs : Sparse T s) {i j : Fin k}
    (hi : r ∈ s) (e : F.Edge i j r) {q : Fin t} (f : F.Edge i j q) : r = q := by
  obtain ⟨a,b,p⟩ := e
  obtain ⟨c,d,u⟩ := f
  have h := hs.force hi p (F.line_at i a) (F.line_at j b)
    (F.either i a c) (F.either j b d) (ban := [q]) (by simp)
    (fun l _ hl pq => hl (List.mem_singleton.mpr ((u l).mp pq)))
  exact List.mem_singleton.mp h

/-- Compare the two signs at i using the opposite side j,l. -/
theorem align (hs : Sparse T s) {i j l : Fin k} {p q r : Fin t}
    {a b c d : Bool} (e : Spot T p (F.endp i a) (F.endp j b))
    (f : Spot T q (F.endp i c) (F.endp l d))
    (hr : r ∈ s) (g : F.Edge j l r) (neq : r ≠ p) (neq' : r ≠ q) : a = c := by
  by_cases hac : a = c
  · exact hac
  have he : (!a) = c := by cases a <;> cases c <;> simp_all
  obtain ⟨u,v,w⟩ := g
  have h := hs.force hr w (F.line_at j u) (F.line_at l v)
    (F.either j u b) (F.either l v d) (ban := [p,q]) (by simp)
  have outside : r ∉ [p,q] := by simp [neq,neq']
  refine False.elim (outside (h ?_))
  rintro m _ hm ⟨h₁,h₂⟩
  have hz := (F.line_at j b).blocked h₁
  apply hm
  cases hn : T.w m (F.endp i a) with
  | false =>
    have h₂' := (F.line_at i a).other hz hn
    rw [he] at h₂'
    exact List.mem_cons_of_mem _ (List.mem_singleton.mpr ((f m).mp ⟨h₂',h₂⟩))
  | true =>
    exact List.mem_cons.mpr (.inl ((e m).mp ⟨hn,h₁⟩))

end Fan

/-- Distinct occupied pairs have distinct private rows. In this
    abstract lemma, no relation is required between the local signs
    selected for different pairs. -/
structure Net (F : Fan T k) (s : List (Fin t)) where
  hit : Fin k → Fin k → Fin t → Prop
  flip : ∀ {i j r}, hit i j r → hit j i r
  diff : ∀ {i j r}, hit i j r → i ≠ j
  apart : ∀ {i j l r}, hit i j r → hit i l r → j = l
  edge : ∀ {i j r}, hit i j r → r ∈ s ∧ F.Edge i j r
  clean : List (Fin k)
  nd : clean.Nodup
  many : 14 ≤ clean.length
  full : ∀ j ∈ clean, ∀ i, j ≠ i → ∃ r, hit i j r

namespace Net
variable {F : Fan T k} (N : Net F s)

theorem fresh (i j l : Fin k) : ∃ p ∈ N.clean, p ≠ i ∧ p ≠ j ∧ p ≠ l := by
  apply Classical.byContradiction
  intro hn
  have sub : N.clean ⊆ [i,j,l] := by
    intro p hp
    simp
    by_cases e : p = i
    · exact .inl e
    by_cases f : p = j
    · exact .inr (.inl f)
    exact .inr (.inr (Classical.byContradiction fun g => hn ⟨p,hp,e,f,g⟩))
  have hh := size_of_subset N.nd sub
  have := N.many
  simp only [List.length_cons,List.length_nil] at hh
  omega

variable {N : Net F s} {i j l : Fin k} {p q r : Fin t} {a b c d : Bool}

theorem to_clean (hs : Sparse T s) (hj : N.hit i j p) (hl : N.hit i l q)
    (e : Spot T p (F.endp i a) (F.endp j b))
    (f : Spot T q (F.endp i c) (F.endp l d))
    (cl : l ∈ N.clean) (ne : l ≠ j) : a = c := by
  obtain ⟨u,hu⟩ := N.full l cl j ne
  obtain ⟨hr,g⟩ := N.edge hu
  have ep : u ≠ p := fun h => N.diff hl (N.apart (N.flip hj) (h ▸ hu))
  have eq : u ≠ q := fun h => N.diff hj (N.apart (N.flip hl) (N.flip (h ▸ hu)))
  exact F.align hs e f hr g ep eq

theorem consistent (hs : Sparse T s) (hj : N.hit i j p) (hl : N.hit i l q)
    (e : Spot T p (F.endp i a) (F.endp j b))
    (f : Spot T q (F.endp i c) (F.endp l d)) : a = c := by
  obtain ⟨v,hv,hvi,hvj,hvl⟩ := N.fresh i j l
  obtain ⟨r,hr⟩ := N.full v hv i hvi
  obtain ⟨_,u,w,g⟩ := N.edge hr
  exact (to_clean hs hj hr e g hv hvj).trans (to_clean hs hl hr f g hv hvl).symm

variable (N : Net F s)

theorem labelled (i : Fin k) : ∃ a j r b,
    N.hit i j r ∧ Spot T r (F.endp i a) (F.endp j b) := by
  obtain ⟨j,hj,hji,_⟩ := N.fresh i i i
  obtain ⟨r,hr⟩ := N.full j hj i hji
  obtain ⟨_,a,b,h⟩ := N.edge hr
  exact ⟨a,j,r,b,hr,h⟩

noncomputable def sign (i : Fin k) : Bool := Classical.choose (N.labelled i)

theorem agrees (hs : Sparse T s) (hj : N.hit i j p)
    (e : Spot T p (F.endp i a) (F.endp j b)) : a = N.sign i := by
  obtain ⟨_,_,_,h,f⟩ := Classical.choose_spec (N.labelled i)
  exact consistent hs hj h e f

noncomputable def oriented (i : Fin k) := F.endp i (N.sign i)

theorem oriented_spot (hs : Sparse T s) (e : N.hit i j r) :
    Spot T r (N.oriented i) (N.oriented j) := by
  obtain ⟨_,a,b,g⟩ := N.edge e
  have h := N.agrees hs e g
  have h' := N.agrees hs (N.flip e) g.flip
  subst a b
  exact g

noncomputable def flags (r : Fin t) : Bits k := fun i => T.w r (N.oriented i)

/-- Oriented arms are actually read on each requested clean pair,
    with every other oriented arm switched off. -/
theorem clean_pair (hs : Sparse T s) (hj : j ∈ N.clean) (hji : j ≠ i) :
    ∃ r, T.w r F.z = false ∧ N.flags r = both i j := by
  obtain ⟨r,hr⟩ := N.full j hj i hji
  have on := (N.oriented_spot hs hr r).mpr rfl
  refine ⟨r,(F.line_at i _).blocked on.1,?_⟩
  funext l
  by_cases hl : l = i
  · subst l; simpa [both,flags] using on.1
  by_cases hl' : l = j
  · subst l; simpa [both,flags] using on.2
  have hf : T.w r (N.oriented l) = false := by
    apply Bool.not_eq_true _ |>.mp
    intro g
    obtain ⟨u,hu⟩ := N.full j hj l (Ne.symm hl')
    have e := (N.oriented_spot hs hu r).mp ⟨g,on.2⟩
    subst u
    exact hl (N.apart (N.flip hu) (N.flip hr))
  simp [flags,both,hl,hl',hf]

end Net
end Erasure.Star

#print axioms Erasure.Star.Sparse.force
#print axioms Erasure.Star.Fan.align
#print axioms Erasure.Star.Net.clean_pair
