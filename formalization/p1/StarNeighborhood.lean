import StarEdges

/-!
# Greedy exposure of a star, and intersections of two stars

At a row distinguishing z from w, all neighbours of z vanish.
Every common neighbour then determines a fresh complement relative
to w, with at most the centre z itself already seen. A local rank
budget bounds how many such determinations can be free.
-/

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

def Adj (E : List (Edge n)) (z x : Fin n) :=
  x ≠ z ∧ ∃ e ∈ E, e z ∧ e x

theorem Adj.swap (a : Adj E z x) : Adj E x z := by
  obtain ⟨d,e,h,r,s⟩ := a
  exact ⟨Ne.symm d,_,h,s,r⟩

theorem Adj.line (p : Pool T G E) (a : Adj E z x) :
    ∃ b ∈ G, Triple T z x b := by
  obtain ⟨d,e,h,r,s⟩ := a
  obtain ⟨_,g⟩ := ((p.mem _).mp h).through r s (Ne.symm d)
  exact ⟨_,g.hb,g.line⟩

theorem Adj.off (p : Pool T G E) (a : Adj E z x) {i : Fin t}
    (h : T.w i z = true) : T.w i x = false := by
  obtain ⟨_,_,l⟩ := a.line p
  exact l.rotate.flip.blocked h

theorem Adj.mem (p : Pool T G E) (a : Adj E z x) : x ∈ G := by
  obtain ⟨_,_,h,_,s⟩ := a
  exact ((p.mem _).mp h).in_G s

theorem double_len {A B : Type} (r : List A) (f g : A → B) :
    (r.flatMap fun i => [f i,g i]).length = 2*r.length := by
  induction r with
  | nil => rfl
  | cons a r ih => simp [ih,Nat.mul_add,Nat.add_comm]; omega

namespace Indexing
variable (I : Indexing T G E z d)

def leaves := (List.finRange d).flatMap fun i => [I.pair i false,I.pair i true]

theorem len : I.leaves.length = 2*d := by
  have h := double_len (List.finRange d) (fun i => I.pair i false) (fun i => I.pair i true)
  rw [List.length_finRange] at h
  exact h

theorem leaf (i : Fin d) (b : Bool) : I.pair i b ∈ I.leaves :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,by cases b <;> simp⟩

theorem adj (P : Pool T G E) : x ∈ I.leaves ↔ Adj E z x := by
  constructor
  · intro h
    obtain ⟨i,_,hx⟩ := List.mem_flatMap.mp h
    have A := I.valid i
    obtain rfl|rfl := (show x = I.pair i false ∨ x = I.pair i true by simpa using hx)
    · exact ⟨Ne.symm A.xa,_,(P.mem _).mpr A.hits,A.here,A.rotate.here⟩
    exact ⟨Ne.symm A.xb,_,(P.mem _).mpr A.hits,A.here,A.rotate.rotate.here⟩
  intro a
  obtain ⟨ne,e,h,he,hx⟩ := a
  obtain ⟨i,rfl⟩ := I.cover _ (in_arms.mpr ⟨h,he⟩)
  obtain ⟨b,rfl⟩ := I.read _ hx ne
  exact I.leaf _ _

theorem nd (P : Pool T G E) : I.leaves.Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · exact fun i _ => List.pairwise_cons.mpr
      ⟨fun x hx => by simpa [List.mem_singleton.mp hx] using (I.valid i).ab, by simp⟩
  apply List.Pairwise.imp _ (P1.Ordered.indices d)
  intro i j hi v hv w hw eq
  subst w
  have f (u) (h : v ∈ [I.pair u false,I.pair u true]) : I.edge u v ∧ z ≠ v := by
    have A := I.valid u
    obtain rfl|rfl := (show v = I.pair u false ∨ v = I.pair u true by simpa using h)
    · exact ⟨A.rotate.here,A.xa⟩
    exact ⟨A.rotate.rotate.here,A.xb⟩
  obtain ⟨iv,ne⟩ := f i hv
  exact hi (I.injective _ _ (P.sep.unique (I.valid i).hits (I.valid j).hits
    (I.valid i).here iv (I.valid j).here (f j hw).1 ne))

def basis := z :: (List.finRange d).map (fun i => I.pair i false)

theorem expose (P : Pool T G E) (hz : z ∈ G) :
    Exposure T G (z::I.leaves) I.basis := by
  refine ⟨List.nodup_cons.mpr ⟨fun h => ((I.adj P).mp h).1 rfl,I.nd P⟩,
    fun _ h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ hz)
      (fun a => ((I.adj P).mp a).mem P),by simp,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|g
    · simp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp g
    exact List.mem_cons_of_mem _ (I.leaf _ _)
  intro f hf he x hx
  have hez : f z = 0 := he z (by simp [basis])
  rcases List.mem_cons.mp hx with rfl|g
  · exact hez
  obtain ⟨i,_,hx⟩ := List.mem_flatMap.mp g
  have fe : f (I.pair i false) = 0 := he _
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
  obtain rfl|rfl := (show x = I.pair i false ∨ x = I.pair i true by simpa using hx)
  · exact fe
  have q := hf.sum (I.valid i).line
  grind

end Indexing

theorem Giant.degree (J : Giant T U G k) (p : Pool T G E) (hz : z ∈ G) : deg E z ≤ k := by
  obtain ⟨I⟩ := p.index z
  have h := I.expose p hz
  have f := size_of_subset h.nd h.sub
  rw [List.length_cons,I.len] at f
  have := J.size
  omega

theorem Exposure.free (J : Giant T U G k) (h : Exposure T G V D)
    {B : List (Fin n)} (nd : B.Nodup) (sub : B ⊆ G)
    (fresh : ∀ x ∈ B, x ∉ V)
    (chart : ∀ f, Space T (List.finRange t) f → Zero V f → Zero B f) :
    V.length + B.length ≤ 2*D.length + 4 := by
  have exp : Exposure T G (V++B) D := by
    refine ⟨List.nodup_append.mpr ⟨h.nd,nd,fun _ hx _ hy e => fresh _ hy (e ▸ hx)⟩,
      fun _ hv => (List.mem_append.mp hv).elim (fun a => h.sub a) (fun a => sub a),
      by rw [List.length_append]; have := h.pos; omega,
      fun _ hd => List.mem_append.mpr (.inl (h.inside hd)),?_⟩
    intro f hf he v hv
    have hz := h.chart f hf he
    exact (List.mem_append.mp hv).elim (hz v) (chart _ hf hz v)
  rw [←List.length_append]
  exact J.local_cost exp.nd exp.sub exp.pos exp.inside exp.chart

theorem Exposure.add (h : Exposure T G V D) (hw : w ∈ G) (fresh : w ∉ V) :
    Exposure T G (w::V) (w::D) := by
  refine ⟨List.nodup_cons.mpr ⟨fresh,h.nd⟩,?_,by simp,?_,?_⟩
  · intro _ hx
    exact (List.mem_cons.mp hx).elim (fun e => e.symm ▸ hw) (fun a => h.sub a)
  · intro _ hx
    exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp_right (fun a => h.inside a))
  intro f hf he v hv
  rcases List.mem_cons.mp hv with rfl|q
  · exact he _ (by simp)
  exact h.chart _ hf (fun _ a => he _ (List.mem_cons_of_mem _ a)) _ q

theorem Giant.common_oriented (J : Giant T U G k) (P : Pool T G E)
    (hz : z ∈ G) (hw : w ∈ G) {i : Fin t} (on : T.w i z = true) (off : T.w i w = false)
    {L : List (Fin n)} (nd : L.Nodup) (both : ∀ y ∈ L, Adj E z y ∧ Adj E w y) :
    L.length ≤ 6 := by
  obtain ⟨I⟩ := P.index z
  let V := z::I.leaves
  have xv : Exposure T G V I.basis := I.expose P hz
  let B := keep G fun b => b ≠ z ∧ ∃ y ∈ L, Triple T w y b
  have nb : B.Nodup := List.filter_sublist.nodup J.conn.nd
  have sub : B ⊆ G := List.filter_sublist.subset
  have fresh (b) (hb : b ∈ B) : b ∉ w::V := by
    obtain ⟨_,ne,y,hy,e⟩ := kept.mp hb
    have one := e.other off ((both _ hy).1.off P on)
    intro eq
    rcases List.mem_cons.mp eq with rfl|eq
    · simp [off] at one
    have h := ((I.adj P).mp ((List.mem_cons.mp eq).resolve_left ne)).off P on
    simp [h] at one
  have chart (f) (hf : Space T (List.finRange t) f) (zero : Zero (w::V) f) :
      Zero B f := by
    intro b hb
    obtain ⟨_,_,y,hy,e⟩ := kept.mp hb
    have ew := zero w (by simp)
    have ey := zero y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      ((I.adj P).mpr (both _ hy).1)))
    have g := hf.sum e
    grind
  have inj (x) (hx : x ∈ L) (y) (hy : y ∈ L) (b) (p : Triple T w x b)
      (q : Triple T w y b) : x = y :=
    P.sep.third ((both _ hx).1.mem P) ((both _ hy).1.mem P) p.flip q.flip
  have vlen : V.length = 2*deg E z+1 := by rw [show V = z::I.leaves by rfl,List.length_cons,I.len]
  have dlen : I.basis.length = deg E z+1 := by simp [Indexing.basis]
  by_cases seen : w ∈ V
  · have cap := xv.free J nb sub (fun b hb v => fresh _ hb (List.mem_cons_of_mem _ v))
      (fun f hf zero => chart f hf (fun a ha => zero a ((List.mem_cons.mp ha).elim
        (fun e => e.symm ▸ seen) id)))
    have pay : L.length ≤ (z::B).length := by
      apply disjoint_charge L _ (fun x b => Triple T w x b) nd _ inj
      intro y hy
      obtain ⟨b,hb,g⟩ := (both _ hy).2.line P
      by_cases e : b = z
      · exact ⟨_,List.mem_cons.mpr (.inl e),g⟩
      exact ⟨b,List.mem_cons_of_mem _ (kept.mpr ⟨hb,e,y,hy,g⟩),g⟩
    rw [List.length_cons] at pay
    omega
  have cap := (xv.add hw seen).free J nb sub fresh chart
  have pay : L.length ≤ B.length := by
    apply disjoint_charge L _ (fun x b => Triple T w x b) nd _ inj
    intro y hy
    obtain ⟨d,e,h,ew,ey⟩ := (both _ hy).2
    obtain ⟨b,A⟩ := ((P.mem _).mp h).through ew ey (Ne.symm d)
    have ne : b ≠ z := by
      intro eq
      have f : Adj E z w :=
        ⟨fun t => by rw [t,on] at off; contradiction,e,h,eq ▸ A.rotate.rotate.here,ew⟩
      exact seen (List.mem_cons_of_mem _ ((I.adj P).mpr f))
    exact ⟨b,kept.mpr ⟨A.hb,ne,y,hy,A.line⟩,A.line⟩
  simp only [List.length_cons] at cap
  omega

theorem Giant.common (J : Giant T U G k) (P : Pool T G E)
    (hz : z ∈ G) (hw : w ∈ G) (ne : z ≠ w)
    {L : List (Fin n)} (nd : L.Nodup) (both : ∀ y ∈ L, Adj E z y ∧ Adj E w y) :
    L.length ≤ 6 := by
  obtain ⟨i,f⟩ : ∃ i, T.w i z ≠ T.w i w := by
    apply Classical.byContradiction
    exact fun h => ne (P.sep _ hz _ hw (fun i => Classical.byContradiction
      fun r => h ⟨i,r⟩))
  cases a : T.w i z <;> cases b : T.w i w
  · exact False.elim (f (a.trans b.symm))
  · exact J.common_oriented P hw hz b a nd (fun _ h => (both _ h).symm)
  · exact J.common_oriented P hz hw a b nd both
  exact False.elim (f (a.trans b.symm))

end Erasure.Star

#print axioms Erasure.Star.Giant.degree
#print axioms Erasure.Star.Giant.common
