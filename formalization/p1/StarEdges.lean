import StarWedges

/-!
# Unordered ordinary triples and the star at a vertex

Each edge is its support predicate. Ordinary triples have three
distinct endpoints; no orientation or order is used to count them.
The star at a vertex can be represented by two ordered endpoints
for each of its incident edges, in arbitrary order.
-/

namespace Erasure.Star
open P1.Spread Latin

variable {n t k : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G : List (Fin n)} {x y z a b : Fin n} {i j : Fin t}

abbrev Edge (n : Nat) := Fin n → Prop

def tri (x a b : Fin n) : Edge n := fun u => u = x ∨ u = a ∨ u = b

structure ArmAt (T : Table n t m) (G : List (Fin n)) (e : Edge n)
    (x a b : Fin n) : Prop where
  hx : x ∈ G
  ha : a ∈ G
  hb : b ∈ G
  xa : x ≠ a
  xb : x ≠ b
  ab : a ≠ b
  line : Triple T x a b
  mark : ∀ y, e y ↔ y = x ∨ y = a ∨ y = b

def Ordinary (T : Table n t m) (G : List (Fin n)) (e : Edge n) :=
  ∃ x a b, ArmAt T G e x a b

variable {e f : Edge n} {E L : List (Edge n)}

theorem ArmAt.flip (h : ArmAt T G e x a b) : ArmAt T G e x b a := by
  refine ⟨h.hx,h.hb,h.ha,h.xb,h.xa,Ne.symm h.ab,h.line.flip,?_⟩
  intro y
  rw [h.mark,or_comm (a := y = a) (b := y = b)]

theorem ArmAt.rotate (h : ArmAt T G e x a b) : ArmAt T G e a b x := by
  refine ⟨h.ha,h.hb,h.hx,h.ab,Ne.symm h.xa,Ne.symm h.xb,h.line.rotate,?_⟩
  intro y
  rw [h.mark]
  grind

theorem ArmAt.here (h : ArmAt T G e x a b) : e x := (h.mark x).mpr (.inl rfl)

theorem ArmAt.hits (h : ArmAt T G e x a b) : Ordinary T G e := ⟨_,_,_,h⟩

theorem ArmAt.eq (h : ArmAt T G e x a b) (g : ArmAt T G f x a b) : e = f := by
  funext v
  exact propext ((h.mark v).trans (g.mark v).symm)

theorem Ordinary.at_vertex (h : Ordinary T G e) (hx : e x) :
    ∃ a b, ArmAt T G e x a b := by
  obtain ⟨z,a,b,q⟩ := h
  rcases (q.mark x).mp hx with rfl|rfl|rfl
  · exact ⟨_,_,q⟩
  · exact ⟨_,_,q.rotate⟩
  exact ⟨_,_,q.rotate.rotate⟩

theorem Ordinary.in_G (h : Ordinary T G e) (hx : e x) : x ∈ G := by
  obtain ⟨a,b,q⟩ := h.at_vertex hx
  exact q.hx

theorem Ordinary.through (h : Ordinary T G e) (hx : e x) (hy : e y) (ne : x ≠ y) :
    ∃ b, ArmAt T G e x y b := by
  obtain ⟨a,b,q⟩ := h.at_vertex hx
  rcases (q.mark y).mp hy with rfl|rfl|rfl
  · contradiction
  · exact ⟨_,q⟩
  exact ⟨_,q.flip⟩

theorem Separated.unique (sep : Separated T G) (he : Ordinary T G e)
    (hf : Ordinary T G f) (ex : e x) (ey : e y) (fx : f x) (fy : f y)
    (ne : x ≠ y) : e = f := by
  obtain ⟨b,p⟩ := he.through ex ey ne
  obtain ⟨c,q⟩ := hf.through fx fy ne
  have h := sep.third p.hb q.hb p.line q.line
  subst c
  exact p.eq q

structure Pool (T : Table n t m) (G : List (Fin n)) (E : List (Edge n)) : Prop where
  sep : Separated T G
  nd : E.Nodup
  mem : ∀ e, e ∈ E ↔ Ordinary T G e

theorem dedup {A : Type} (r : List A) :
    ∃ L : List A, L.Nodup ∧ ∀ x, x ∈ L ↔ x ∈ r := by
  induction r with
  | nil => exact ⟨[],by simp,fun _ => Iff.rfl⟩
  | cons a r ih =>
    obtain ⟨L,nd,eq⟩ := ih
    by_cases h : a ∈ L
    · refine ⟨L,nd,fun x => ?_⟩
      rw [List.mem_cons,←eq]
      exact ⟨Or.inr,fun e => e.elim (fun f => f.symm ▸ h) id⟩
    exact ⟨a::L,List.nodup_cons.mpr ⟨h,nd⟩,by simp [eq]⟩

theorem Giant.pool (J : Giant T U G k) : ∃ E, Pool T G E := by
  let L := G.flatMap fun x => G.flatMap fun a => G.map (tri x a)
  obtain ⟨E,nd,eq⟩ := dedup (keep L (Ordinary T G))
  refine ⟨E,fun _ hx _ hy => J.reps.sep _ (J.sub hx) _ (J.sub hy),nd,?_⟩
  intro e
  rw [eq,kept]
  refine ⟨And.right,fun g => ⟨?_,g⟩⟩
  obtain ⟨x,a,b,h⟩ := g
  exact List.mem_flatMap.mpr ⟨x,h.hx,List.mem_flatMap.mpr
    ⟨a,h.ha,List.mem_map.mpr ⟨b,h.hb,funext (fun i => propext (h.mark i).symm)⟩⟩⟩

noncomputable def arms (E : List (Edge n)) (x : Fin n) :=
  keep E (fun f => f x)

noncomputable def deg (E : List (Edge n)) (x : Fin n) := (arms E x).length

theorem in_arms : e ∈ arms E x ↔ e ∈ E ∧ e x := kept

theorem Pool.arm_nd (p : Pool T G E) (x : Fin n) : (arms E x).Nodup :=
  List.filter_sublist.nodup p.nd

theorem Pool.arm (p : Pool T G E) (h : e ∈ arms E x) :
    ∃ a b, ArmAt T G e x a b :=
  ((p.mem _).mp (in_arms.mp h).1).at_vertex (in_arms.mp h).2

theorem Pool.off (p : Pool T G E) (h : e ∈ arms E x) (g : f ∈ arms E x)
    (hy : e y) (fy : f y) (d : x ≠ y) : e = f :=
  p.sep.unique ((p.mem _).mp (in_arms.mp h).1) ((p.mem _).mp (in_arms.mp g).1)
    (in_arms.mp h).2 hy (in_arms.mp g).2 fy d

theorem get_unique {A : Type} {l : List A} (nd : l.Nodup)
    {i j : Fin l.length} (e : l.get i = l.get j) : i = j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a l ih =>
    obtain ⟨fresh,n⟩ := List.nodup_cons.mp nd
    rcases i with ⟨_|i,hi⟩ <;> rcases j with ⟨_|j,hj⟩
    · rfl
    · have he : a = l.get ⟨j,by simpa using hj⟩ := e
      exact False.elim (fresh (he.symm ▸ l.get_mem _))
    · have he : l.get ⟨i,by simpa using hi⟩ = a := e
      exact False.elim (fresh (he ▸ l.get_mem _))
    have eq := ih n (i := ⟨i,by simpa using hi⟩) (j := ⟨j,by simpa using hj⟩) e
    have : i = j := congrArg Fin.val eq
    subst j
    rfl

structure Indexing (T : Table n t m) (G : List (Fin n)) (E : List (Edge n))
    (z : Fin n) (b : Nat) where
  edge : Fin b → Edge n
  pair : Fin b → Bool → Fin n
  valid : ∀ i, ArmAt T G (edge i) z (pair i false) (pair i true)
  injective : ∀ i j, edge i = edge j → i = j
  cover : ∀ e ∈ arms E z, ∃ i, edge i = e

theorem Pool.index (p : Pool T G E) (z : Fin n) :
    Nonempty (Indexing T G E z (deg E z)) := by
  let e (i : Fin (deg E z)) := (arms E z).get i
  have witness (i : Fin (deg E z)) : ∃ f : Bool → Fin n,
      ArmAt T G (e i) z (f false) (f true) := by
    obtain ⟨a,b,h⟩ := p.arm (List.get_mem (arms E z) i)
    exact ⟨fun x => if x then b else a,h⟩
  exact ⟨⟨e,fun i => Classical.choose (witness i),fun i => Classical.choose_spec (witness i),
    fun _ _ q => get_unique (p.arm_nd z) q,fun _ h => List.get_of_mem h⟩⟩


structure Meets (T : Table n t m) (G : List (Fin n)) (i : Fin t)
    (e f : Edge n) (z : Fin n) : Prop where
  first : Ordinary T G e
  second : Ordinary T G f
  diff : e ≠ f
  ez : e z
  fz : f z
  spot : ∃ x, e x ∧ x ≠ z ∧ ∃ y, f y ∧ y ≠ z ∧ Spot T i x y

theorem Meets.flip (h : Meets T G i e f z) : Meets T G i f e z := by
  obtain ⟨x,ex,dx,y,fy,dy,q⟩ := h.spot
  exact ⟨h.second,h.first,Ne.symm h.diff,h.fz,h.ez,_,fy,dy,_,ex,dx,q.flip⟩

theorem Wedge.meets (w : Wedge T G i) (h : Sparse T s) (hi : i ∈ s) :
    ∃ z ∈ G, ∃ e f, Meets T G i e f z := by
  obtain ⟨z,hz,x,hx,y,hy,a,ha,b,hb,l,r,q⟩ := w
  obtain ⟨zx,za,xa⟩ := q.simple h hi l
  obtain ⟨zy,zb,yb⟩ := q.flip.simple h hi r
  have A : ArmAt T G (tri z x a) z x a := ⟨hz,hx,ha,zx,za,xa,l,fun _ => Iff.rfl⟩
  have B : ArmAt T G (tri z y b) z y b := ⟨hz,hy,hb,zy,zb,yb,r,fun _ => Iff.rfl⟩
  refine ⟨_,hz,_,_,A.hits,B.hits,?_,A.here,B.here,_,A.rotate.here,
    Ne.symm zx,_,B.rotate.here,Ne.symm zy,q⟩
  intro eq
  obtain ⟨_,p⟩ := A.hits.through A.rotate.here (eq.symm ▸ B.rotate.here) (q.ne h hi)
  have on := (q i).mpr rfl
  have off := p.line.blocked on.2
  rw [on.1] at off
  contradiction

theorem Meets.only (hs : Sparse T s) (hi : i ∈ s)
    (h : Meets T G i e f z) (g : Meets T G j e f z) : i = j := by
  obtain ⟨x,ex,dx,y,fy,dy,q⟩ := h.spot
  obtain ⟨u,eu,du,v,fv,dv,p⟩ := g.spot
  obtain ⟨a,A⟩ := h.first.through h.ez ex (Ne.symm dx)
  obtain ⟨b,B⟩ := h.second.through h.fz fy (Ne.symm dy)
  exact List.mem_singleton.mp (hs.force hi q A.line B.line
    (((A.mark u).mp eu).resolve_left du) (((B.mark v).mp fv).resolve_left dv)
    (ban := [j]) (by simp) (fun r _ off h => off (List.mem_singleton.mpr ((p r).mp h))))

theorem Meets.axis {w : Fin n} (p : Separated T G)
    (h : Meets T G i e f z) (g : Meets T G j e f w) : z = w :=
  Classical.byContradiction (fun ne => h.diff
    (p.unique h.first h.second h.ez g.ez h.fz g.fz ne))

def Through (T : Table n t m) (G : List (Fin n)) (z : Fin n) (i : Fin t) :=
  ∃ e f, Meets T G i e f z

def Indexing.fan (I : Indexing T G E z k) : Fan T k :=
  ⟨z,I.pair,fun i => (I.valid i).line⟩

theorem Indexing.read (I : Indexing T G E z k) (r : Fin k)
    (hx : I.edge r x) (dx : x ≠ z) : ∃ b, I.pair r b = x := by
  rcases (((I.valid r).mark x).mp hx).resolve_left dx with h|h
  · exact ⟨false,h.symm⟩
  exact ⟨true,h.symm⟩

theorem Indexing.ticket (I : Indexing T G E z k) (P : Pool T G E)
    (h : Through T G z i) : ∃ a b, a ≠ b ∧ I.fan.Edge a b i := by
  obtain ⟨e,f,w⟩ := h
  obtain ⟨a,rfl⟩ := I.cover _ (in_arms.mpr ⟨(P.mem _).mpr w.first,w.ez⟩)
  obtain ⟨b,rfl⟩ := I.cover _ (in_arms.mpr ⟨(P.mem _).mpr w.second,w.fz⟩)
  obtain ⟨x,ex,dx,y,fy,dy,q⟩ := w.spot
  obtain ⟨u,rfl⟩ := I.read a ex dx
  obtain ⟨v,rfl⟩ := I.read b fy dy
  exact ⟨a,b,fun e => w.diff (congrArg _ e),u,v,q⟩

theorem Indexing.packing (I : Indexing T G E z k) (P : Pool T G E) (hk : 0 < k)
    {r : List (Fin t)} (nr : r.Nodup) (sub : r ⊆ s)
    (through : ∀ i ∈ r, Through T G z i) : ∃ D : Packing I.fan s, D.rows = r := by
  have pick (i : Fin t) : ∃ p : Fin k × Fin k, i ∈ r → p.1 ≠ p.2 ∧ I.fan.Edge p.1 p.2 i := by
    by_cases h : i ∈ r
    · obtain ⟨a,b,u,v⟩ := I.ticket P (through i h)
      exact ⟨(a,b),fun _ => ⟨u,v⟩⟩
    exact ⟨(⟨0,hk⟩,⟨0,hk⟩),fun e => False.elim (h e)⟩
  exact ⟨⟨r,nr,sub,fun i => (Classical.choose (pick i)).1,
    fun i => (Classical.choose (pick i)).2,fun i hi => (Classical.choose_spec (pick i) hi).1,
    fun i hi => (Classical.choose_spec (pick i) hi).2⟩,rfl⟩

end Erasure.Star

#print axioms Erasure.Star.Meets.only
#print axioms Erasure.Star.Indexing.packing
