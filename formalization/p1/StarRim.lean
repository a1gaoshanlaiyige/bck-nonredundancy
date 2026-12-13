import PrivateExact

/-!
# Charging a missing wedge to the complement of any chosen star

The two private products of a grid are related by transposition.
If neither gives a wedge, they have disjoint endpoints. Each has an
endpoint *outside* the star and its other endpoint is among at most
51 distinguished labels. Thus the loss vanishes with the residual
set, instead of being charged unconditionally against every star.
-/

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

variable {i j : Fin t} {q : Nat} {r : List (Fin t)}

theorem Grid.otherSpot (g : Grid T U i) : Spot T i g.w g.v := by
  intro j
  rw [←g.spot j]
  have p := g.top j
  have b := g.bottom j
  have l := g.left j
  have u := g.right j
  unfold one at *
  have eq : (T.w j g.r).toNat + (T.w j g.u).toNat =
      (T.w j g.w).toNat + (T.w j g.v).toNat := by omega
  clear p b l u
  cases h₁ : T.w j g.r <;> cases h₂ : T.w j g.u <;>
    cases h₃ : T.w j g.w <;> cases h₄ : T.w j g.v <;>
    simp [h₁,h₂,h₃,h₄] at * <;> omega

def Grid.turn (g : Grid T U i) : Grid T U i :=
  ⟨g.x,g.b,g.w,g.a,g.y,g.v,g.r,g.u,
    g.memX,g.memB,g.memW,g.memA,g.memY,g.memV,g.memR,g.memU,
    g.left,g.right,g.top,g.bottom,g.otherSpot⟩

theorem Grid.separate (g : Grid T U i) (J : Giant T U G k)
    (hr : g.r ∈ G) (miss : ¬ Wedge T G i) :
    g.r ≠ g.w ∧ g.r ≠ g.v ∧ g.u ≠ g.w ∧ g.u ≠ g.v := by
  obtain ⟨x,a,r,b,y,u,w,v⟩ := g.inside J.shut hr
  exact ⟨fun t => miss ⟨_,b,_,r,_,u,_,x,_,y,t.symm ▸ g.left.rotate,g.bottom.flip,g.spot⟩,
    fun t => miss ⟨_,y,_,r,_,u,_,a,_,b,t.symm ▸ g.right.rotate,g.bottom.rotate,g.spot⟩,
    fun t => miss ⟨_,x,_,r,_,u,_,a,_,b,g.top.flip,t.symm ▸ g.left.flip,g.spot⟩,
    fun t => miss ⟨_,a,_,r,_,u,_,x,_,y,g.top.rotate,t.symm ▸ g.right.flip,g.spot⟩⟩

theorem Spot.star (P : Pool T G E) (I : Indexing T G E z d)
    (hz : z ∈ G) (p : Spot T i a b)
    (ha : a ∈ z::I.leaves) (hb : b ∈ z::I.leaves)
    (hs : Sparse T s) (hi : i ∈ s) : Wedge T G i := by
  have atI := (p i).mpr rfl
  rcases List.mem_cons.mp ha with rfl|u
  · rcases List.mem_cons.mp hb with h|v
    · exact False.elim (p.ne hs hi h.symm)
    have f := ((I.adj P).mp v).off P atI.1
    exact False.elim (Bool.false_ne_true (f.symm.trans atI.2))
  have f := (I.adj P).mp u
  rcases List.mem_cons.mp hb with rfl|v
  · exact False.elim (Bool.false_ne_true ((f.off P atI.2).symm.trans atI.1))
  have g := (I.adj P).mp v
  obtain ⟨x,hx,h⟩ := f.line P
  obtain ⟨y,hy,l⟩ := g.line P
  exact ⟨z,hz,a,f.mem P,b,g.mem P,x,hx,y,hy,h,l,p⟩

theorem charge_twice {A B : Type} {s : List A} {L : List B} {p : A → B → Prop}
    (nd : s.Nodup)
    (two : ∀ i ∈ s, ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ p i x ∧ p i y)
    (unique : ∀ i ∈ s, ∀ j ∈ s, ∀ x, p i x → p j x → i = j) :
    2*s.length ≤ L.length := by
  classical
  induction s generalizing L with
  | nil => simp
  | cons i s ih =>
    obtain ⟨off,ns⟩ := List.nodup_cons.mp nd
    obtain ⟨x,hx,y,hy,d,u,v⟩ := two i List.mem_cons_self
    have hy' := (List.mem_erase_of_ne (Ne.symm d)).mpr hy
    have sub : s ⊆ i::s := List.subset_cons_of_subset _ (List.Subset.refl _)
    have place (j) (hj : j ∈ s) (a) (ha : a ∈ L) (w : p j a) :
        a ∈ (L.erase x).erase y := by
      have ne : j ≠ i := fun h => off (h ▸ hj)
      have out (b) (hb : p i b) : a ≠ b := fun e =>
        ne (unique j (sub hj) i List.mem_cons_self b (e ▸ w) hb)
      exact (List.mem_erase_of_ne (out y v)).mpr ((List.mem_erase_of_ne (out x u)).mpr ha)
    have c : 2*s.length ≤ ((L.erase x).erase y).length := by
      apply ih ns _ (fun a ha b hb => unique a (sub ha) b (sub hb))
      intro j hj
      obtain ⟨a,ha,b,hb,d,e,f⟩ := two j (sub hj)
      exact ⟨a,place _ hj _ ha e,b,place _ hj _ hb f,d,e,f⟩
    have := List.length_pos_of_mem hy'
    rw [List.length_erase_of_mem hy',List.length_erase_of_mem hx] at c
    rw [List.length_erase_of_mem hx] at this
    rw [List.length_cons]
    omega

theorem Grid.payment (g : Grid T U i) (J : Giant T U G k) (P : Pool T G E)
    (hz : z ∈ G) (I : Indexing T G E z d)
    {B : List (Fin n)} (cover : ∀ a ∈ G, Special T G a → a ∈ B)
    (hr : g.r ∈ G) (hs : Sparse T s) (hi : i ∈ s) (miss : ¬ Wedge T G i) :
    ∃ p ∈ Anchor.box (without G (z::I.leaves)) B,
      (p.1 = g.r ∨ p.1 = g.u) ∧ Spot T i p.1 p.2 := by
  have hu := g.link _ J.shut hr
  have p := (g.wedge_or_cut J.shut hr hs hi).resolve_left miss
  have choose (a) (ha : a ∈ G) (out : a ∉ z::I.leaves) (b) (hb : b ∈ B) :
      (a,b) ∈ Anchor.box (without G (z::I.leaves)) B :=
    List.mem_flatMap.mpr ⟨a,omitted.mpr ⟨ha,out⟩,List.mem_map.mpr ⟨b,hb,rfl⟩⟩
  by_cases e : g.r ∈ z::I.leaves
  · have out : g.u ∉ z::I.leaves := fun h => miss (g.spot.star P I hz e h hs hi)
    exact ⟨(g.u,g.r),choose _ hu out _ (cover _ hr ⟨_,hu,p⟩),.inr rfl,g.spot.flip⟩
  exact ⟨(g.r,g.u),choose _ hr e _ (cover _ hu ⟨_,hr,p.flip⟩),.inl rfl,g.spot⟩

theorem Grid.two_payments (g : Grid T U i) (J : Giant T U G k) (P : Pool T G E)
    (hz : z ∈ G) (I : Indexing T G E z d)
    {B : List (Fin n)} (cover : ∀ a ∈ G, Special T G a → a ∈ B)
    (hr : g.r ∈ G) (hs : Sparse T s) (hi : i ∈ s) (miss : ¬ Wedge T G i) :
    let R := Anchor.box (without G (z::I.leaves)) B
    ∃ p ∈ R, ∃ r ∈ R, p.1 ≠ r.1 ∧ Spot T i p.1 p.2 ∧ Spot T i r.1 r.2 := by
  obtain ⟨p,hp,a,h⟩ := g.payment J P hz I cover hr hs hi miss
  have hw : g.turn.r ∈ G := (g.inside J.shut hr).2.2.2.2.2.2.1
  obtain ⟨r,hr',b,l⟩ := g.turn.payment J P hz I cover hw hs hi miss
  have sep := g.separate J hr miss
  change r.1 = g.w ∨ r.1 = g.v at b
  exact ⟨p,hp,r,hr',by grind,h,l⟩

def Inner (T : Table n t m) (U G : List (Fin n)) (i : Fin t) :=
  ∃ g : Grid T U i, g.r ∈ G

theorem Giant.sharp_wedges (J : Giant T U G k) (P : Pool T G E) (C : Chief G E k z q)
    (hs : Sparse T s)
    (miss : ∀ i ∈ r, ¬ Wedge T G i) (nr : r.Nodup) (sub : r ⊆ s) :
    2*r.length ≤ 46*(2*q+1) ∧ (q = 0 → r.length = 0) := by
  obtain ⟨I⟩ := P.index z
  let W := z::I.leaves
  let R := without G W
  let O := without U G
  have exp : Exposure T G W I.basis := I.expose P C.root
  have len : R.length + O.length ≤ 2*q+1 := by
    have cut := omit_len J.conn.nd exp.nd exp.sub
    have size := omit_len J.reps.nd J.conn.nd J.sub
    have := J.left
    have e := C.size
    have w : W.length = 2 * deg E z + 1 := by rw [show W = z::I.leaves by rfl,List.length_cons,I.len]
    unfold R O
    omega
  let A := keep r (Inner T U G)
  let D := without r A
  have na : A.Nodup := List.filter_sublist.nodup nr
  have paid : A.length + D.length = r.length := omit_len nr na List.filter_sublist.subset
  have outer : D.length ≤ Anchor.bin O.length := by
    apply PairCharge.count D (omit_nd A nr) O (Spot T)
      (fun _ _ _ h => h.flip) _ (fun _ _ _ _ _ _ h g => h.only g)
    intro i hi
    obtain ⟨seen,out⟩ := omitted.mp hi
    obtain ⟨g⟩ := hs.grid J.reps (sub seen)
    have off : g.r ∉ G := fun f => out (kept.mpr ⟨seen,⟨g,f⟩⟩)
    exact ⟨_,omitted.mpr ⟨g.memR,off⟩,_,omitted.mpr
      ⟨g.memU,fun h => off ((Form.link g _ J.shut).mpr h)⟩,g.spot.ne hs (sub seen),g.spot⟩
  obtain ⟨B,bound,cover⟩ := J.exceptions
  have pay : ∀ i ∈ A, ∃ p ∈ Anchor.box R B, ∃ r ∈ Anchor.box R B,
      p.1 ≠ r.1 ∧ Spot T i p.1 p.2 ∧ Spot T i r.1 r.2 := by
    intro i hi
    obtain ⟨seen,g,hr⟩ := kept.mp hi
    exact g.two_payments J P C.root I cover hr hs (sub seen) (miss _ seen)
  have cost : 2*A.length ≤ (Anchor.box R B).length := by
    apply charge_twice (L := Anchor.box R B) (p := fun i (p : Fin n × Fin n) => Spot T i p.1 p.2) na _
      (fun _ _ _ _ _ p q => p.only q)
    intro i hi
    obtain ⟨u,hu,v,hv,ne,p,q⟩ := pay _ hi
    exact ⟨u,hu,v,hv,fun e => ne (congrArg Prod.fst e),p,q⟩
  rw [Anchor.box_size] at cost
  have u : O.length ≤ 5 := J.refined.2
  have v := Nat.mul_le_mul_left O.length u
  have w := Nat.mul_le_mul_left R.length bound
  have bin := bin_eq O.length
  refine ⟨by omega,?_⟩
  intro eq
  have h : O.length = 0 ∨ O.length = 1 := by omega
  have empty : A = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨u,hu,v,hv,d,_⟩ := pay i hi
    have first (p) (h : p ∈ Anchor.box R B) : p.1 ∈ R := by
      obtain ⟨a,ha,hf⟩ := List.mem_flatMap.mp h
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hf
      exact ha
    have lim := size_of_subset (show [u.1,v.1].Nodup by simp [d])
      (show [u.1,v.1] ⊆ R by simp [first u hu,first v hv])
    simp at lim
    omega
  rw [empty,List.length_nil] at paid
  have zero : Anchor.bin O.length = 0 := by rcases h with e|e <;> rw [e] <;> decide
  omega

theorem Chief.budget (J : Giant T U G k) (P : Pool T G E)
    (C : Chief G E k z q) (hs : Sparse T s) (nd : s.Nodup)
    (loss : t ≤ s.length+15) :
    let r := keep s (Wedge T G)
    r.Nodup ∧ r ⊆ s ∧ (∀ i ∈ r, Wedge T G i) ∧
    2 * Anchor.bin k ≤ 2*r.length + 92*q + 76 ∧
      (q = 0 → Anchor.bin k ≤ r.length + 15) := by
  intro r
  have nr : r.Nodup := List.filter_sublist.nodup nd
  have sub : r ⊆ s := List.filter_sublist.subset
  have cost := J.sharp_wedges (r := without s r) P C hs
    (fun _ hi g => (omitted.mp hi).2 (kept.mpr ⟨(omitted.mp hi).1,g⟩))
    (omit_nd r nd) (omit_sub _ _)
  have count := omit_len nd nr sub
  have := J.large
  exact ⟨nr,sub,fun _ hi => (kept.mp hi).2,by omega,by intro; omega⟩

end Erasure.Star

#print axioms Erasure.Star.Giant.sharp_wedges
#print axioms Erasure.Star.Chief.budget
