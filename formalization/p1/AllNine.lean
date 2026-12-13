import MixedUpper

/-!
# Nine entries: full Boolean BCK, including nonpermutation rejections

All words are in row order; a nine-tuple is represented by the pair
(first eight entries, last entry). The five words of BoolBCK are
as in arXiv:2610.38664v1, §1, and Plus includes the identity.

The general chain theorem allows a *different* subset of Plus in
each test. A rejection need not be a permutation. Witnesses for
nonpermutation rejections form a triangular system in the n-dimensional
space of centered labels. All remaining witnesses project to Mixed.
-/

namespace BoolBCK

abbrev Nine (D : Type) := P1.Eight D × D
abbrev Word := Nine Bool

def evaluate {D : Type} (σ : D → Bool) (c : Nine D) : Word :=
  (P1.evaluate σ c.1,σ c.2)

abbrev P (z : Word) : Prop :=
  z = ((true,false,false, false,false,true, false,true),false) ∨
  z = ((false,true,false, true,false,false, false,false),true) ∨
  z = ((false,true,false, false,false,true, true,false),false) ∨
  z = ((false,false,true, true,false,false, false,true),false) ∨
  z = ((false,false,true, false,true,false, true,false),false)

abbrev Plus (z : Word) := z = (P1.target,true) ∨ P z

def Chain (n t : Nat) (R : Fin t → Word → Prop) : Prop :=
  ∃ c : Fin t → Nine (Fin n), ∀ i, ∃ σ : Fin n → Bool,
    ¬ R i (evaluate σ (c i)) ∧ ∀ j, j < i → R j (evaluate σ (c j))

def Ordered (n t : Nat) := Chain n t (fun _ => P)

def Ordinary (n t : Nat) : Prop :=
  ∃ c : Fin t → Nine (Fin n), ∀ i, ∃ σ : Fin n → Bool,
    ∀ j, P (evaluate σ (c j)) ↔ j ≠ i

open P1.Dynamic P1.Trace
variable {n t : Nat} {R : Fin t → Word → Prop}

theorem Ordinary.ordered (h : Ordinary n t) : Ordered n t := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun i => ?_⟩
  obtain ⟨σ,hσ⟩ := hc i
  exact ⟨σ,fun he => (hσ i).mp he rfl,fun j hj => (hσ j).mpr (by omega)⟩

set_option synthInstance.maxSize 1024 in
local instance wordDec : DecidableEq Word := inferInstance

theorem project {u : Word} (h : Plus u) : P1.Q u.1 := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [P1.Q,P1.P,P1.target]

theorem project_inj {u v : Word} (hu : Plus u) (hv : Plus v)
    (h : u.1 = v.1) : u = v := by
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | rfl | simp [P1.target] at h

private def bit (b : Bool) : Nat := if b then 1 else 0

set_option synthInstance.maxSize 1024 in
private theorem table : ∀ x a s b y u w v z : Bool,
    Plus ((x,a,s,b,y,u,w,v),z) ↔
    bit x + bit a + bit s = 1 ∧ bit b + bit y + bit u = 1 ∧
    bit w + bit v + bit z = 1 ∧ bit x + bit b + bit w = 1 ∧
    bit a + bit y + bit v = 1 ∧ bit s + bit u + bit z = 1 := by decide

def center (b : Bool) : Rat := 3 * (bit b : Rat) - 1

private theorem line {a b c : Bool} :
    center a + center b + center c = 0 ↔ bit a + bit b + bit c = 1 := by
  rw [← Rat.natCast_inj]
  simp only [center,Rat.natCast_add,show ((1:Nat):Rat)=1 from rfl]
  grind

def ZeroLines {A : Type} (c : Nine A) (f : A → Rat) :=
  let ((x,a,s,b,y,u,w,v),z) := c
  f x + f a + f s = 0 ∧ f b + f y + f u = 0 ∧ f w + f v + f z = 0 ∧
  f x + f b + f w = 0 ∧ f a + f y + f v = 0 ∧ f s + f u + f z = 0

theorem center_iff {A : Type} (c : Nine A) (σ : A → Bool) :
    ZeroLines c (fun i => center (σ i)) ↔ Plus (evaluate σ c) := by
  rcases c with ⟨⟨x,a,s,b,y,u,w,v⟩,z⟩
  simp only [ZeroLines,evaluate,P1.evaluate,line,table]

theorem closed {A : Type} (c : Nine A) : Closed (ZeroLines c) := by
  rcases c with ⟨⟨x,a,s,b,y,u,w,v⟩,z⟩
  constructor
  · simp [ZeroLines,Rat.add_zero]
  · intro f g k hf hg
    simp only [ZeroLines,axpy] at *
    grind

private theorem stable {A : Type} (c : Nine A)
    (f g : A → Rat) (k : Rat) (hf : ¬ZeroLines c f) (hg : ZeroLines c g) :
    ¬ZeroLines c (axpy f g k) := by
  intro h
  have he : axpy (axpy f g k) g (-k) = f := by funext z; unfold axpy; grind
  exact hf (he ▸ (closed c).2 _ _ (-k) h hg)

/-- The exceptional tests in a chain cost at most n, with no
    affine constant coordinate. -/
theorem exceptional (r : List (Fin t)) (hr : r.Nodup)
    (c : Fin t → Nine (Fin n)) (σ : Fin t → Fin n → Bool)
    (hx : ∀ i ∈ r, ¬ Plus (evaluate (σ i) (c i)))
    (hy : ∀ i j, j < i → Plus (evaluate (σ i) (c j))) :
    r.length ≤ n := by
  have ht : Tri (fun i => ZeroLines (c i)) (fun i f => ¬ZeroLines (c i) f)
      r (fun i j => center (σ i j)) := by
    intro i hi
    exact ⟨fun h => hx i hi ((center_iff _ _).mp h),
      fun j _ he => (center_iff _ _).mpr (hy _ _ he)⟩
  obtain ⟨s,V,_,_,hl,hv,hz⟩ :=
    clear_tri _ _ (fun i => closed (c i)) (fun i => stable (c i))
      r hr _ ht (List.finRange n)
  have hs : s = [] := by
    apply Classical.byContradiction
    intro he
    let i := s.get ⟨0,List.length_pos_iff.mpr he⟩
    have hi : i ∈ s := s.get_mem _
    have hm := (hv i hi).1
    have eq : V i = fun _ => 0 := funext fun j => hz i hi _ (List.mem_finRange _)
    rw [eq] at hm
    exact hm (closed _).1
  simpa [hs] using hl

private theorem sorted (m : Nat) : (List.finRange m).Pairwise (fun x y => x < y) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj he
  rw [List.getElem_finRange,List.getElem_finRange]
  exact he

/-- Nonexceptional tests form a mixed-target list after dropping one
    coordinate. Projection is injective on the six permutations. -/
theorem Chain.extract (h : Chain n t R) (hr : ∀ i w, R i w → Plus w) :
    ∃ k, P1.Mixed n k ∧ t ≤ k + n := by
  obtain ⟨c,hc⟩ := h
  let σ := fun i => Classical.choose (hc i)
  have hw : ∀ i, ¬R i (evaluate (σ i) (c i)) ∧
      ∀ j, j < i → R j (evaluate (σ i) (c j)) :=
    fun i => Classical.choose_spec (hc i)
  have hp : ∀ i j, j < i → Plus (evaluate (σ i) (c j)) :=
    fun i j hj => hr _ _ ((hw i).2 j hj)
  let test := fun i => decide (Plus (evaluate (σ i) (c i)))
  let l := (List.finRange t).filter test
  let r := (List.finRange t).filter fun i => !(test i)
  have he : l.length + r.length = t := by
    simpa using (List.filter_append_perm test (List.finRange t)).length_eq
  have hg : ∀ i ∈ l, Plus (evaluate (σ i) (c i)) :=
    fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  have hb : ∀ i ∈ r, ¬ Plus (evaluate (σ i) (c i)) := by
    intro i hi
    simpa only [test,Bool.not_eq_true',decide_eq_false_iff_not] using
      (List.mem_filter.mp hi).2
  have hs := exceptional r ((P1.Ordered.indices t).sublist List.filter_sublist) c σ hb hp
  have hn : l.Pairwise (fun x y => x < y) := (sorted t).filter _
  refine ⟨l.length,⟨fun i => (c (l.get i)).1,fun i => σ (l.get i),?_⟩,by omega⟩
  intro i
  refine ⟨project (hg _ (l.get_mem i)),?_⟩
  intro j hj
  have ht : l.get j < l.get i := List.pairwise_iff_getElem.mp hn j.val i.val j.isLt i.isLt hj
  refine ⟨project (hp _ _ ht),?_⟩
  intro hz
  have eq := project_inj (hp _ _ ht) (hg _ (l.get_mem j)) hz
  have hR := (hw _).2 _ ht
  rw [eq] at hR
  exact (hw _).1 hR

theorem Chain.shifted (h : Chain n t R) (hr : ∀ i w, R i w → Plus w) :
    (t-4*n)^3 ≤ 139968*n^4 := by
  obtain ⟨k,hk,ht⟩ := h.extract hr
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega : t-4*n ≤ k-3*n) _) hk.shifted

theorem Chain.upper (h : Chain n t R) (hr : ∀ i w, R i w → Plus w) :
    t^3 ≤ 56^3*n^4 := by
  by_cases ht : t ≤ 56*n
  · have h₁ : n^3 ≤ n^4 := by
      by_cases hn : n = 0
      · simp [hn]
      · exact Nat.pow_le_pow_right (by omega) (by decide)
    apply Nat.le_trans (Nat.pow_le_pow_left ht _)
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ h₁
  · apply Nat.le_of_mul_le_mul_left (c:=52^3) _ (by decide)
    calc
      52^3 * t^3 = (52*t)^3 := (Nat.mul_pow _ _ _).symm
      _ ≤ (56*(t-4*n))^3 := Nat.pow_le_pow_left (by omega) _
      _ = 56^3 * (t-4*n)^3 := Nat.mul_pow _ _ _
      _ ≤ 56^3 * (52^3 * n^4) := Nat.mul_le_mul_left _
        (Nat.le_trans (h.shifted hr) (Nat.mul_le_mul_right _ (by decide)))
      _ = 52^3 * (56^3 * n^4) := by grind

theorem Ordered.upper (h : Ordered n t) : t^3 ≤ 56^3*n^4 :=
  Chain.upper h (fun _ _ e => Or.inr e)

theorem Ordinary.upper (h : Ordinary n t) : t^3 ≤ 56^3*n^4 := h.ordered.upper

end BoolBCK

#print axioms BoolBCK.center_iff
#print axioms BoolBCK.exceptional
#print axioms BoolBCK.Chain.extract
#print axioms BoolBCK.Chain.shifted
#print axioms BoolBCK.Chain.upper
#print axioms BoolBCK.Ordered.upper
#print axioms BoolBCK.Ordinary.upper
