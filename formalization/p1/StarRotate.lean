import StarCredit

/-!
# Incremental moment charts

Adjoining an independent coordinate to an r-dimensional chart would
usually cost r+1 new quadratic entries. If its neighbour in an old
line is nonconstant, rotate the old chart to include the neighbour.
The mixed product with the new label is zero and saves a slot.
-/

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

variable {X F W B : List (Fin n)} {i : Fin t} {q : Nat}

variable {r : List (Fin t)}


open P1.Trace
/-- Given independence of x from a set V, a chart determining the
    value at x after V can exchange one of its labels for x. -/
theorem rotate_chart (T : Table n t m) (s : List (Fin t))
    (wide : ∃ f, Space T s f ∧ Zero V f ∧ f x ≠ 0)
    (controls : ∀ f, Space T s f → Zero V f → Zero D f → f x = 0) :
    ∃ p ∈ D, ∀ f, Space T s f → Zero V f → f x = 0 → Zero (D.erase p) f → Zero D f := by
  apply Classical.byContradiction
  intro no
  have witness (p) (hp : p ∈ D) :
      ∃ f, Space T s f ∧ Zero V f ∧ f x = 0 ∧ f p ≠ 0 ∧ ∀ y ∈ D, y ≠ p → f y = 0 := by
    apply Classical.byContradiction
    intro none
    refine no ⟨p,hp,?_⟩
    intro f hf hz eq cut y hy
    by_cases e : y = p
    · subst y
      exact Classical.byContradiction fun hn => none ⟨_,hf,hz,eq,hn,
        fun z h ne => cut z ((List.mem_erase_of_ne ne).mpr h)⟩
    exact cut y ((List.mem_erase_of_ne e).mpr hy)
  have erase (l : List (Fin n)) (sub : l ⊆ D) :
      ∃ f, Space T s f ∧ Zero V f ∧ f x ≠ 0 ∧ Zero l f := by
    induction l with
    | nil =>
      obtain ⟨f,hf,hz,ne⟩ := wide
      exact ⟨_,hf,hz,ne,by simp [Forest.Zero]⟩
    | cons p l ih =>
      obtain ⟨f,hf,hz,ne,cut⟩ := ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
      obtain ⟨g,hg,hv,hx,hp,fresh⟩ := witness p (sub List.mem_cons_self)
      refine ⟨axpy f g (-(f p/g p)),(space_closed T s).2 _ _ _ hf hg,
        fun y hy => by simp [axpy,hz y hy,hv y hy,Rat.add_zero],by simp [axpy,hx,ne,Rat.add_zero],?_⟩
      intro y hy
      by_cases q : y = p
      · subst y
        unfold axpy
        rw [Rat.neg_mul,Rat.div_mul_cancel hp,Rat.add_neg_cancel]
      simp only [axpy,fresh y (sub hy) q,Rat.mul_zero,Rat.add_zero]
      exact cut y ((List.mem_cons.mp hy).resolve_left q)
  obtain ⟨f,hf,hz,ne,cut⟩ := erase D (List.Subset.refl _)
  exact ne (controls _ hf hz cut)

def OpenAt (T : Table n t m) (s : List (Fin t)) (V : List (Fin n)) (x : Fin n) :=
  ∃ f, Space T s f ∧ Zero V f ∧ f x ≠ 0

def Silent (T : Table n t m) (x : Fin n) := ∀ i, T.w i x = false

namespace Form

theorem Valid.disjoint {F : Data n} (h : Valid T s F) (l : Triple T x a b) :
    matrix F x a = 0 := by
  have all (y : Fin n) := h.quad y _ 1 (total_hom x a b)
    (fun i _ => (total_one x a b T i).mpr (l i))
  have p := all x
  have q := all a
  have r := all b
  unfold total diag at p q r
  rw [h.sym a x] at q
  rw [h.sym b x,h.sym b a] at r
  grind

def Block (T : Table n t m) (s : List (Fin t)) (V : List (Fin n)) (d : Nat) :=
  ∃ L : List (Slot n), L.length ≤ d ∧
    ∀ F, Valid T s F → F none = 0 → Zero L F →
      ∀ x ∈ V, ∀ y ∈ V, matrix F x y = 0

theorem Block.cost (h : Block T s V d) (U : List (Fin n)) :
    Cost T s U V d := by
  obtain ⟨L,cap,law⟩ := h
  exact ⟨L,cap,fun _ f e z _ a _ b _ => law _ f e z _ a _ b⟩

theorem Block.forced (h : Block T s V d) (no : ¬OpenAt T s V a) :
    Block T s (a::V) d := by
  obtain ⟨L,cap,law⟩ := h
  refine ⟨L,cap,?_⟩
  intro F hf hz clear
  have extend {f} (ok : Space T s f) (clear : Zero V f) : f a = 0 :=
    Classical.byContradiction fun ne => no ⟨_,ok,clear,ne⟩
  have old := law _ hf hz clear
  have diagV : Zero V (diag F) := fun v hv => old v hv v hv
  have axis : Zero V (matrix F a) := fun v hv =>
    (hf.sym _ _).trans (extend (hf.col_tangent (diagV v hv)) (old v hv))
  have ga := extend (hf.lin_tangent hz) diagV
  intro u hu v hv
  rcases List.mem_cons.mp hu with rfl|p <;> rcases List.mem_cons.mp hv with rfl|q
  · exact ga
  · exact axis _ q
  · exact (hf.sym _ _).trans (axis _ p)
  exact old _ p _ q

theorem Block.next (h : Block T s V d) (chart : ChartOn T s V D) :
    Block T s (a::V) (d+D.length+1) := by
  obtain ⟨L,cap,law⟩ := h
  refine ⟨some (a,a)::(D.map fun v => some (a,v)) ++ L,?_,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_map]
    omega
  intro F hf hz clear
  have item : ∀ v ∈ D, matrix F a v = 0 := fun v hv => clear _ (by simp; grind)
  have old := law _ hf hz (fun v hv => clear _ (by simp; grind))
  have diagV : diag F a = 0 := clear _ (by simp)
  have axis := chart _ (hf.col_tangent diagV) item
  intro u hu v hv
  rcases List.mem_cons.mp hu with rfl|p <;> rcases List.mem_cons.mp hv with rfl|q
  · exact diagV
  · exact axis _ q
  · exact (hf.sym _ _).trans (axis _ p)
  exact old _ p _ q


theorem Block.save (h : Block T s V d) (chart : ChartOn T s V D) (hx : x ∈ V)
    (p : OpenAt T s [] x) (l : Triple T x a b) :
    Block T s (a::V) (d+D.length) := by
  obtain ⟨j,hj,drop⟩ := rotate_chart (V:=[]) (D:=D) T s p (fun f hf _ hz => chart f hf hz x hx)
  obtain ⟨L,cap,law⟩ := h
  refine ⟨some (a,a)::((D.erase j).map fun v => some (a,v)) ++ L,?_,?_⟩
  · simp only [List.length_append,List.length_cons,List.length_map,List.length_erase_of_mem hj]
    have := List.length_pos_of_mem hj
    omega
  intro F hf hz clear
  have item : Zero (D.erase j) (matrix F a) := fun v hv => clear _ (by simp; grind)
  have old := law _ hf hz (fun v hv => clear _ (by simp; grind))
  have diagV : diag F a = 0 := clear _ (by simp)
  have eq := (hf.sym a x).trans (hf.disjoint l)
  have axis := chart _ (hf.col_tangent diagV)
    (drop _ (hf.col_tangent diagV) (by simp [Forest.Zero]) eq item)
  intro u hu v hv
  rcases List.mem_cons.mp hu with rfl|p <;> rcases List.mem_cons.mp hv with rfl|q
  · exact diagV
  · exact axis _ q
  · exact (hf.sym _ _).trans (axis _ p)
  exact old _ p _ q

theorem Block.one (T : Table n t m) (s : List (Fin t)) (x : Fin n) :
    Block T s [x] 1 := by
  refine ⟨[some (x,x)],by simp,?_⟩
  intro F _ _ hz a ha b hb
  simp only [List.mem_singleton] at ha hb
  subst a b
  exact hz _ (by simp)

theorem Block.relax {d' : Nat} (h : Block T s V d) (le : d ≤ d') : Block T s V d' := by
  obtain ⟨L,hL,ok⟩ := h
  exact ⟨L,Nat.le_trans hL le,ok⟩

end Form
end Erasure.Star

#print axioms Erasure.Star.Form.Block.save
