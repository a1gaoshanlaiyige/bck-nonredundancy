import StarRectangle

/-!
# Twice charging each exceptional inside row

Each such row has two unordered private pairs on the at most 46
special labels in the component. Their four endpoints are distinct;
no private pair can be used by two different rows.
-/

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

variable {B : List (Fin n)} {i : Fin t} {r : List (Fin t)}

theorem Giant.two_pairs (J : Giant T U G k)
    (hs : Sparse T s) (inside : ∀ i ∈ r, Inner T U G i)
    (miss : ∀ i ∈ r, ¬Wedge T G i) (nd : r.Nodup) (sub : r ⊆ s) :
    2*r.length ≤ 1035 := by
  obtain ⟨B,bound,cover⟩ := J.exceptions
  let ix := Fin r.length
  let g (i : ix) := Classical.choose (inside _ (r.get_mem i))
  have seen (i : ix) : (g i).r ∈ G := Classical.choose_spec (inside _ (r.get_mem i))
  let l := (List.finRange r.length).flatMap fun a => [(a,false),(a,true)]
  have nl : l.Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _; simp
    apply List.Pairwise.imp _ (P1.Ordered.indices r.length)
    intro i j ne a ha b hb eq
    simp at ha hb
    grind
  let ends (i : ix) (b : Bool) (x) := if b then x = (g i).w ∨ x = (g i).v
    else x = (g i).r ∨ x = (g i).u
  let rel := fun (p : ix × Bool) x y => Spot T (r.get p.1) x y ∧
    ends p.1 p.2 x ∧ ends p.1 p.2 y
  have charge : l.length ≤ Anchor.bin B.length := by
    apply PairCharge.count l nl B rel (fun _ _ _ h => ⟨h.1.flip,h.2.2,h.2.1⟩)
    · rintro ⟨i,b⟩ _
      have h := sub (r.get_mem i)
      have off := miss _ (r.get_mem i)
      have hr := seen i
      have hu := (g i).link _ J.shut hr
      have hw : (g i).turn.r ∈ G := ((g i).inside J.shut hr).2.2.2.2.2.2.1
      have hv := (g i).turn.link _ J.shut hw
      cases b
      · have p := ((g i).wedge_or_cut J.shut hr hs h).resolve_left off
        exact ⟨_,cover _ hr ⟨_,hu,p⟩,_,cover _ hu ⟨_,hr,p.flip⟩,
          (g i).spot.ne hs h,(g i).spot,Or.inl rfl,Or.inr rfl⟩
      have p := ((g i).turn.wedge_or_cut J.shut hw hs h).resolve_left off
      exact ⟨_,cover _ hw ⟨_,hv,p⟩,_,cover _ hv ⟨_,hw,p.flip⟩,
        (g i).otherSpot.ne hs h,(g i).otherSpot,Or.inl rfl,Or.inr rfl⟩
    rintro ⟨i,b⟩ _ ⟨j,c⟩ _ x y ⟨p,f,_⟩ ⟨q,h,_⟩
    have eq : i = j := get_unique nd (p.only q)
    subst j
    have sep := (g i).separate J (seen i) (miss _ (r.get_mem i))
    cases b <;> cases c <;> simp [ends] at f h ⊢ <;> grind
  have len : l.length = 2*r.length := by
    have a := double_len (List.finRange r.length) (fun i => (i,false)) (fun i => (i,true))
    rw [List.length_finRange] at a
    exact a
  exact len ▸ Nat.le_trans charge (Nat.le_trans (Anchor.bin_mono bound)
    (show Anchor.bin 46 ≤ 1035 by decide))

theorem Giant.both_axes (J : Giant T U G k) (P : Pool T G E) :
    2*Anchor.bin k ≤ 2*tally G (price E)+1085 := by
  obtain ⟨s,nd,loss,hs⟩ := J.trim
  let r := keep s (Wedge T G)
  have nr : r.Nodup := List.filter_sublist.nodup nd
  have sub : r ⊆ s := List.filter_sublist.subset
  have pay : r.length ≤ tally G (price E) := P.total hs nr sub (fun _ h => (kept.mp h).2)
  let D := without s r
  let A := keep D (Inner T U G)
  let O := without U G
  have d : D.Nodup := omit_nd _ nd
  have na : A.Nodup := List.filter_sublist.nodup d
  have use : A ⊆ D := List.filter_sublist.subset
  have bill := J.two_pairs hs (fun _ h => (kept.mp h).2) (fun i h g =>
    (omitted.mp (use h)).2 (kept.mpr ⟨(omitted.mp (use h)).1,g⟩)) na (use.trans (omit_sub _ _))
  have outer : (without D A).length ≤ Anchor.bin O.length := by
    apply PairCharge.count _ (omit_nd A d) O (Spot T)
      (fun _ _ _ h => h.flip) _ (fun _ _ _ _ _ _ h g => h.only g)
    intro i hi
    obtain ⟨seen,out⟩ := omitted.mp hi
    have h := (omitted.mp seen).1
    obtain ⟨g⟩ := hs.grid J.reps h
    have off : g.r ∉ G := fun f => out (kept.mpr ⟨seen,⟨g,f⟩⟩)
    exact ⟨_,omitted.mpr ⟨g.memR,off⟩,_,omitted.mpr
      ⟨g.memU,fun h => off ((Form.link g _ J.shut).mpr h)⟩,g.spot.ne hs h,g.spot⟩
  have a := Nat.le_trans outer (Anchor.bin_mono J.refined.2)
  rw [show Anchor.bin 5 = 10 by decide] at a
  have b := omit_len nd nr sub
  have c := omit_len d na use
  have e := J.large
  change 2*A.length ≤ 1035 at bill
  change r.length + D.length = s.length at b
  omega

end Erasure.Star

#print axioms Erasure.Star.Giant.both_axes
