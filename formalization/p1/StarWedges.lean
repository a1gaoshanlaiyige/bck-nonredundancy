import StarReserve

/-!
# The wedge alternative

In a nonlinear private test, a top or bottom rim entry that reappears
on a side immediately gives a pair of lines through a shared centre.
Otherwise reserve either rim point and determine it from the other.
This avoids a case split on all coincidences among the corners.
-/

namespace Erasure.Star
open P1.Spread Latin

variable {n t k : Nat} {m : Fin t → Mode} {T : Table n t m}
    {s : List (Fin t)} {U G : List (Fin n)} {i : Fin t} {x y z a b : Fin n}

theorem Spot.fresh (e : Spot T i x y) (h : Sparse T s) (hi : i ∈ s) :
    ∃ j, T.w j x = false := by
  apply Classical.byContradiction
  intro hn
  have q := h.bit y [i] (by simp) (fun j _ off => by
    have hx : T.w j x = true := by
      cases eq : T.w j x
      · exact False.elim (hn ⟨j,eq⟩)
      rfl
    exact Bool.eq_false_iff.mpr (fun hy =>
      off (List.mem_singleton.mpr ((e j).mp ⟨hx,hy⟩)))) i hi
  rw [((e i).mpr rfl).2] at q
  contradiction

theorem Spot.ne (e : Spot T i x y) (h : Sparse T s) (hi : i ∈ s) : x ≠ y := by
  intro eq
  subst y
  have q := h.bit x [i] (by simp) (fun j _ off =>
    Bool.eq_false_iff.mpr (fun h => off (List.mem_singleton.mpr ((e j).mp ⟨h,h⟩)))) i hi
  rw [((e i).mpr rfl).1] at q
  contradiction

theorem Spot.simple (e : Spot T i x y) (h : Sparse T s) (hi : i ∈ s)
    (l : Triple T z x a) : z ≠ x ∧ z ≠ a ∧ x ≠ a := by
  have hx := ((e i).mpr rfl).1
  have f := l.blocked hx
  have g := l.rotate.rotate.flip.blocked hx
  obtain ⟨j,hj⟩ := e.fresh h hi
  refine ⟨fun q => by rw [q,hx] at f; contradiction,?_,fun q => by rw [←q,hx] at g; contradiction⟩
  intro q
  have p := l j
  rw [q,hj] at p
  cases ha : T.w j a <;> simp [one,ha] at p

def Wedge (T : Table n t m) (G : List (Fin n)) (i : Fin t) :=
  ∃ z ∈ G, ∃ x ∈ G, ∃ y ∈ G, ∃ a ∈ G, ∃ b ∈ G,
    Triple T z x a ∧ Triple T z y b ∧ Spot T i x y

namespace Grid
variable (g : Grid T U i)

theorem inside (sh : Shut T U G) (hr : g.r ∈ G) :
    g.x ∈ G ∧ g.a ∈ G ∧ g.r ∈ G ∧ g.b ∈ G ∧ g.y ∈ G ∧ g.u ∈ G ∧
      g.w ∈ G ∧ g.v ∈ G := by
  have x := sh _ hr _ g.memX _ g.memA g.top.rotate.rotate
  have a := sh _ hr _ g.memA _ g.memX g.top.rotate.rotate.flip
  have b := sh _ x _ g.memB _ g.memW g.left
  have y := sh _ a _ g.memY _ g.memV g.right
  exact ⟨x,a,hr,b,y,g.link _ sh hr,sh _ x _ g.memW _ g.memB g.left.flip,
    sh _ a _ g.memV _ g.memY g.right.flip⟩

theorem wedge_or_cut (sh : Shut T U G) (hr : g.r ∈ G)
    (hs : Sparse T s) (hi : i ∈ s) : Wedge T G i ∨ Paired T G g.r g.u := by
  obtain ⟨x,a,r,b,y,u,w,v⟩ := g.inside sh hr
  by_cases rw' : g.r = g.w
  · exact .inl ⟨_,b,_,r,_,u,_,x,_,y,rw'.symm ▸ g.left.rotate,g.bottom.flip,g.spot⟩
  by_cases rv' : g.r = g.v
  · exact .inl ⟨_,y,_,r,_,u,_,a,_,b,rv'.symm ▸ g.right.rotate,g.bottom.rotate,g.spot⟩
  by_cases uw' : g.u = g.w
  · exact .inl ⟨_,x,_,r,_,u,_,a,_,b,g.top.flip,uw'.symm ▸ g.left.flip,g.spot⟩
  by_cases uv' : g.u = g.v
  · exact .inl ⟨_,a,_,r,_,u,_,x,_,y,g.top.rotate,uv'.symm ▸ g.right.flip,g.spot⟩
  have different := g.spot.ne hs hi
  have on := (g.spot i).mpr rfl
  have hx := g.top.flip.blocked on.1
  have ha := g.top.rotate.blocked on.1
  have hy := g.bottom.rotate.blocked on.2
  have hb := g.bottom.flip.blocked on.2
  have nr (z) (old : T.w i z = false) : g.r ≠ z :=
    fun e => by rw [←e,on.1] at old; contradiction
  have nu (z) (old : T.w i z = false) : g.u ≠ z :=
    fun e => by rw [←e,on.2] at old; contradiction
  refine .inr ⟨⟨i,g.spot⟩,?_,?_⟩
  · refine ⟨[g.x,g.a,g.b,g.y,g.r,g.w,g.v],?_,by simp,by simp,?_,?_⟩
    · simp [x,a,b,y,r,w,v]
    · simp [nu _ hx,nu _ ha,nu _ hb,nu _ hy,Ne.symm different,uw',uv']
    intro X shut seen
    have f := shut _ seen g.x (by simp) g.a (by simp) g.top.rotate.rotate
    have l := shut _ seen g.a (by simp) g.x (by simp) g.top.rotate.rotate.flip
    exact ⟨_,shut _ f g.b (by simp) g.w (by simp) g.left,
      _,shut _ l g.y (by simp) g.v (by simp) g.right,g.bottom⟩
  refine ⟨[g.x,g.a,g.b,g.y,g.u,g.w,g.v],?_,by simp,by simp,?_,?_⟩
  · simp [x,a,b,y,u,w,v]
  · simp [nr _ hx,nr _ ha,nr _ hb,nr _ hy,different,rw',rv']
  intro X shut seen
  have f := shut _ seen g.b (by simp) g.y (by simp) g.bottom.rotate.rotate
  have l := shut _ seen g.y (by simp) g.b (by simp) g.bottom.rotate.rotate.flip
  exact ⟨_,shut _ f g.x (by simp) g.w (by simp) g.left.rotate.flip,
    _,shut _ l g.a (by simp) g.v (by simp) g.right.rotate.flip,g.top⟩

end Grid

/- Counting unordered pairs from any list. -/
namespace PairCharge
variable {A I : Type}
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


theorem count (s : List I) (nd : s.Nodup) (L : List A)
    (R : I → A → A → Prop)
    (flip : ∀ i x y, R i x y → R i y x)
    (live : ∀ i ∈ s, ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ R i x y)
    (only : ∀ i ∈ s, ∀ j ∈ s, ∀ x y, R i x y → R j x y → i = j) :
    s.length ≤ Anchor.bin L.length := by
  have pay : s.length ≤ (strictPairs L).length := by
    apply disjoint_charge _ _ (fun i p => R i p.1 p.2) nd
    · intro i hi
      obtain ⟨x,hx,y,hy,ne,f⟩ := live i hi
      rcases strictPairs_mem hx hy ne with h|h
      · exact ⟨(x,y),h,f⟩
      exact ⟨(y,x),h,flip _ _ _ f⟩
    exact fun _ hi _ hj _ => only _ hi _ hj _ _
  have h := strictPairs_length L
  rw [Nat.pow_two] at h
  have := bin_eq L.length
  omega

end PairCharge

theorem Giant.wedges (J : Giant T U G k) :
    ∃ s r : List (Fin t), s.Nodup ∧ Sparse T s ∧ r.Nodup ∧ r ⊆ s ∧
      (∀ i ∈ r, Wedge T G i) ∧ Anchor.bin k ≤ r.length + 1290 := by
  obtain ⟨s,nd,loss,hs⟩ := J.trim
  obtain ⟨B,bound,cover⟩ := J.exceptions
  let r := keep s (Wedge T G)
  let D := without s r
  let L := B ++ without U G
  have nr : r.Nodup := List.filter_sublist.nodup nd
  have sub : r ⊆ s := List.filter_sublist.subset
  have cap : D.length ≤ Anchor.bin L.length := by
    apply PairCharge.count D (omit_nd r nd) L (Spot T)
      (fun _ _ _ h => h.flip) _ (fun _ _ _ _ _ _ e f => e.only f)
    intro i hi
    obtain ⟨seen,off⟩ := omitted.mp hi
    obtain ⟨g⟩ := hs.grid J.reps seen
    refine ⟨g.r,?_,g.u,?_,g.spot.ne hs seen,g.spot⟩
    · by_cases e : g.r ∈ G
      · have pair := (g.wedge_or_cut J.shut e hs seen).resolve_left
          (fun f => off (kept.mpr ⟨seen,f⟩))
        exact List.mem_append.mpr (.inl (cover _ e ⟨_,g.link _ J.shut e,pair⟩))
      exact List.mem_append.mpr (.inr (omitted.mpr ⟨g.memR,e⟩))
    by_cases e : g.u ∈ G
    · have f := (Form.link g G J.shut).mpr e
      have pair := (g.wedge_or_cut J.shut f hs seen).resolve_left
        (fun z => off (kept.mpr ⟨seen,z⟩))
      exact List.mem_append.mpr (.inl (cover _ e ⟨_,f,pair.flip⟩))
    exact List.mem_append.mpr (.inr (omitted.mpr ⟨g.memU,e⟩))
  have cut := J.refined.2
  have count := Anchor.bin_mono (show L.length ≤ 51 by unfold L; rw [List.length_append]; omega)
  have len : r.length + D.length = s.length := omit_len nd nr sub
  have threshold := J.large
  rw [show Anchor.bin 51 = 1275 by decide] at count
  exact ⟨s,r,nd,hs,nr,sub,fun _ h => (kept.mp h).2,by omega⟩

end Erasure.Star

#print axioms Erasure.Star.Grid.wedge_or_cut
#print axioms Erasure.Star.Giant.wedges
