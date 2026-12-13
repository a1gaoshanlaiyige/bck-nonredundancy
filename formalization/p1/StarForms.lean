import StarLines

/-!
# Local quadratic dimension without a rank API

All computations are over the rationals. Tangent vectors obey the
homogeneous part of every true affine law on a specified row list.
A chart on a block only needs to determine zero of these vectors.
Symmetric degree-two coordinates on the chart, including its diagonal,
then control all entries of the block after the constant has been
cleared. The constant is paid only once for the entire table.
-/

namespace Erasure.Star
open P1.Trace P1.Dynamic Forest
variable {n t : Nat} {m : Fin t → Mode} {T : Star.Table n t m}
  {s r : List (Fin t)} {U G D : List (Fin n)} {x a b : Fin n}

def bit (b : Bool) : Rat := if b then 1 else 0

def row (T : Star.Table n t m) (i : Fin t) := fun x => bit (T.w i x)

def Hom (p : (Fin n → Rat) → Rat) :=
  ∀ f g c, p (axpy f g c) = p f + c * p g

def Holds (T : Star.Table n t m) (s : List (Fin t)) (p : (Fin n → Rat) → Rat)
    (d : Rat) := ∀ i ∈ s, p (row T i) = d

def Space (T : Star.Table n t m) (s : List (Fin t)) (f : Fin n → Rat) :=
  ∀ p d, Hom p → Holds T s p d → p f = 0

theorem Hom.zero {p : (Fin n → Rat) → Rat} (hp : Hom p) : p (fun _ => 0) = 0 := by
  have h := hp (fun _ => 0) (fun _ => 0) 1
  have hz : axpy (fun _ => 0) (fun _ => 0) 1 = fun _ : Fin n => 0 := by
    funext x; simp [axpy] <;> grind
  rw [hz] at h
  grind

theorem space_closed (T : Star.Table n t m) (s : List (Fin t)) :
    Closed (Space T s) := by
  refine ⟨fun _ _ hp _ => hp.zero,?_⟩
  intro f g c hf hg p d hp hh
  rw [hp,hf _ _ hp hh,hg _ _ hp hh,Rat.mul_zero,Rat.add_zero]

theorem Space.restrict {f} (hf : Space T s f) (sub : s ⊆ r) : Space T r f :=
  fun p d hp hh => hf p d hp (fun _ hi => hh _ (sub hi))

theorem Space.diff {i j} (hi : i ∈ s) (hj : j ∈ s) (T : Star.Table n t m) :
    Space T s (axpy (row T i) (row T j) (-1)) := by
  intro p d hp hh
  rw [hp,hh i hi,hh j hj]
  grind

def total (x a b : Fin n) := fun f : Fin n → Rat => f x + f a + f b

theorem total_hom (x a b : Fin n) : Hom (total x a b) := by
  intro f g c
  unfold total axpy
  grind

theorem total_one (x a b : Fin n) (T : Star.Table n t m) (i : Fin t) :
    total x a b (row T i) = 1 ↔ Latin.one (T.w i x) (T.w i a) (T.w i b) := by
  cases hx : T.w i x <;> cases ha : T.w i a <;> cases hb : T.w i b <;>
    simp [total,row,bit,hx,ha,hb,Latin.one] <;> grind

theorem Space.sum {f} (hf : Space T s f) (e : Triple T x a b) : f x + f a + f b = 0 :=
  hf (total x a b) 1 (total_hom _ _ _) (fun i _ => (total_one _ _ _ _ i).mpr (e i))

theorem Space.twin {f} (hf : Space T s f) (e : ∀ i, T.w i x = T.w i a) :
    f x = f a := by
  have hp : Hom (fun g : Fin n → Rat => g x - g a) := by
    intro f g c
    unfold axpy
    grind
  have h := hf _ 0 hp (fun i _ => by simp [row,e i] <;> grind)
  grind

def ChartOn (T : Star.Table n t m) (s : List (Fin t)) (G D : List (Fin n)) :=
  ∀ f, Space T s f → Zero D f → Zero G f

theorem ChartOn.restrict (h : ChartOn T r G D) (sub : s ⊆ r) : ChartOn T s G D :=
  fun _ hf => h _ (hf.restrict sub)

namespace Form
abbrev Slot (n : Nat) := Option (Fin n × Fin n)
abbrev Data (n : Nat) := Slot n → Rat
def matrix (F : Data n) (x y : Fin n) := F (some (x,y))
def diag (F : Data n) (x : Fin n) := matrix F x x
def feature (f : Fin n → Rat) : Data n
  | none => 1
  | some p => f p.1 * f p.2

structure Valid (T : Star.Table n t m) (s : List (Fin t)) (F : Data n) : Prop where
  sym : ∀ x y, matrix F x y = matrix F y x
  lin : ∀ p d, Hom p → Holds T s p d → p (diag F) = d * F none
  quad : ∀ x p d, Hom p → Holds T s p d → p (matrix F x) = d * diag F x

theorem square (T : Star.Table n t m) {i} (hi : i ∈ s) :
    Valid T s (feature (row T i)) := by
  have read : diag (feature (row T i)) = row T i := by
    funext x
    cases hx : T.w i x <;> simp [diag,matrix,feature,row,bit,hx]
  refine ⟨fun _ _ => Rat.mul_comm _ _,?_,?_⟩
  · intro p d hp hh
    rw [read,hh _ hi]
    simp [feature]
  intro x p d hp hh
  have e : matrix (feature (row T i)) x =
      axpy (fun _ => 0) (row T i) (row T i x) := by
    funext a
    simp [matrix,axpy,feature] <;> grind
  rw [read,e,hp,hp.zero,hh _ hi,Rat.zero_add,Rat.mul_comm]

theorem valid_closed (T : Star.Table n t m) (s : List (Fin t)) :
    Closed (Valid T s) := by
  constructor
  · refine ⟨fun _ _ => rfl,fun _ _ hp _ => ?_,fun _ _ _ hp _ => ?_⟩ <;>
      exact hp.zero.trans (Rat.mul_zero _).symm
  intro F G k hf hg
  constructor
  · intro x y
    change matrix F x y + k * matrix G x y = matrix F y x + k * matrix G y x
    rw [hf.sym,hg.sym]
  · intro p d hp hh
    change p (axpy (diag F) (diag G) k) = d * (F none + k * G none)
    rw [hp,hf.lin _ _ hp hh,hg.lin _ _ hp hh]
    grind
  intro x p d hp hh
  change p (axpy (matrix F x) (matrix G x) k) = d * (diag F x + k * diag G x)
  rw [hp,hf.quad _ _ _ hp hh,hg.quad _ _ _ hp hh]
  grind

theorem Valid.lin_tangent {F} (h : Valid T s F) (hz : F none = 0) :
    Space T s (diag F) :=
  fun p d hp hh => (h.lin p d hp hh).trans (by rw [hz,Rat.mul_zero])

theorem Valid.col_tangent {F} (h : Valid T s F) (hz : diag F x = 0) :
    Space T s (matrix F x) :=
  fun p d hp hh => (h.quad x p d hp hh).trans (by rw [hz,Rat.mul_zero])

def slots : List (Fin n) → List (Slot n)
  | [] => []
  | x::l => ((x::l).map fun y => some (x,y)) ++ slots l

theorem slots_length (l : List (Fin n)) :
    (slots l).length = Anchor.bin (l.length+1) := by
  induction l with
  | nil => simp [slots,Anchor.bin]
  | cons a r ih =>
    rw [slots,List.length_append,List.length_map,List.length_cons,ih,
      Anchor.bin_add (r.length+1) 1]
    simp [show Anchor.bin 1 = 0 by decide,Nat.add_comm]

theorem slots_mem (l : List (Fin n)) (hx : x ∈ l) (hy : a ∈ l) :
    some (x,a) ∈ slots l ∨ some (a,x) ∈ slots l := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    rw [slots]
    rcases List.mem_cons.mp hx with rfl|hx
    · exact .inl (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,hy,rfl⟩)))
    rcases List.mem_cons.mp hy with rfl|hy
    · exact .inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,hx,rfl⟩)))
    exact (ih hx hy).imp (fun h => List.mem_append.mpr (.inr h))
      (fun h => List.mem_append.mpr (.inr h))

def Link (T : Star.Table n t m) (U : List (Fin n)) (x y : Fin n) :=
  ∀ G, Shut T U G → (x ∈ G ↔ y ∈ G)

theorem link (g : Grid T U i) : Link T U g.r g.u := by
  intro G hg
  refine ⟨g.link _ hg,fun hu => ?_⟩
  have b := hg _ hu _ g.memB _ g.memY g.bottom.rotate.rotate
  have x := hg _ b _ g.memX _ g.memW g.left.rotate.flip
  exact hg _ x _ g.memR _ g.memA g.top.flip

def Cost (T : Star.Table n t m) (s : List (Fin t)) (U G : List (Fin n)) (d : Nat) :=
  ∃ L : List (Slot n), L.length ≤ d ∧ ∀ F, Valid T s F → F none = 0 →
    Zero L F → ∀ x ∈ G, ∀ y ∈ G, Link T U x y → matrix F x y = 0

theorem price (U : List (Fin n)) (h : ChartOn T s G D) (sub : D ⊆ G) :
    Cost T s U G (Anchor.bin (D.length+1)) := by
  refine ⟨slots D,by simp [slots_length],?_⟩
  intro F hf hz z
  have v (x) (hx : x ∈ D) (y) (hy : y ∈ D) : matrix F x y = 0 := by
    rcases slots_mem D hx hy with hv|hv
    · exact z _ hv
    exact (hf.sym x y).trans (z _ hv)
  have hd : Zero G (diag F) := h _ (hf.lin_tangent hz) (fun x hx => v x hx x hx)
  have rows (x) (hx : x ∈ D) : Zero G (matrix F x) :=
    h _ (hf.col_tangent (hd x (sub hx))) (v x hx)
  intro x hx y hy _
  exact h _ (hf.col_tangent (hd x hx)) (fun a ha => (hf.sym x a).trans (rows a ha x hx)) y hy

theorem Cost.join {V X Y : List (Fin n)} {d e : Nat}
    (a : Cost T s U X d) (b : Cost T s U Y e)
    (sub : V ⊆ X ++ Y) (cut : Shut T U X) :
    Cost T s U V (d+e) := by
  obtain ⟨A,cap,hA⟩ := a
  obtain ⟨B,limit,hB⟩ := b
  refine ⟨A++B,by rw [List.length_append]; omega,?_⟩
  intro F hf hz h0 x hx y hy hxy
  have eq := hxy _ cut
  by_cases test : x ∈ X
  · exact hA F hf hz (zero_append.mp h0).1 _ test _ (eq.mp test) hxy
  exact hB F hf hz (zero_append.mp h0).2
    _ ((List.mem_append.mp (sub hx)).resolve_left test)
    _ ((List.mem_append.mp (sub hy)).resolve_left (fun h => test (eq.mpr h))) hxy

theorem Cost.relax {d e : Nat} (a : Cost T s U G d) (h : d ≤ e) :
    Cost T s U G e := by
  obtain ⟨A,cap,hA⟩ := a
  exact ⟨A,by omega,hA⟩

private def Hom' (p : Data n → Rat) := ∀ f g k, p (axpy f g k) = p f + k * p g

private theorem private_test (u : Reps T U) (i : Fin t) :
    ∃ p : Data n → Rat, Hom' p ∧ (∀ j, p (feature (row T j)) = 0 ↔ j ≠ i) ∧
      ∀ F, F none = 0 → (∀ x ∈ U, ∀ y ∈ U, Link T U x y → matrix F x y = 0) → p F = 0 := by
  rcases u.row i with ⟨x,hx,a,ha,b,hb,h⟩ | hg
  · refine ⟨fun F => total x a b (diag F) - F none,?_,?_,?_⟩
    · intro F G k
      change total x a b (axpy (diag F) (diag G) k) - (F none + k*G none) = _
      rw [total_hom]
      grind
    · intro j
      have read : diag (feature (row T j)) = row T j := by
        funext l
        cases hv : T.w j l <;> simp [diag,matrix,feature,row,bit,hv]
      dsimp only
      rw [read,← h j,←total_one x a b T j]
      change _ - (1 : Rat) = 0 ↔ _
      grind
    intro F hz hv
    have d (x) (hx : x ∈ U) : diag F x = 0 := hv _ hx _ hx (fun _ _ => Iff.rfl)
    simp only [total,d _ hx,d _ ha,d _ hb,hz]
    grind
  let g := Classical.choice hg
  refine ⟨fun F => matrix F g.r g.u,fun _ _ _ => rfl,?_,fun _ _ hz =>
    hz _ g.memR _ g.memU (link g)⟩
  intro j
  rw [Ne,←g.spot j]
  cases hr : T.w j g.r <;> cases hu : T.w j g.u <;>
    simp [matrix,feature,row,bit,hr,hu] <;> grind

theorem Cost.bound (u : Reps T U) {d : Nat} (cost : Cost T s U U d)
    (nd : s.Nodup) : s.length ≤ d + 1 := by
  obtain ⟨L,cap,done⟩ := cost
  let v := fun i => Classical.choose (private_test u i)
  have law (i) : Hom' (v i) ∧ (∀ j, v i (feature (row T j)) = 0 ↔ j ≠ i) ∧
      ∀ F, F none = 0 → (∀ x ∈ U, ∀ y ∈ U, Link T U x y → matrix F x y = 0) → v i F = 0 :=
    Classical.choose_spec (private_test u i)
  let pass := fun i F => Valid T s F ∧ v i F = 0
  let hit := fun i F => Valid T s F ∧ v i F ≠ 0
  have h₀ := valid_closed T s
  have closed (i) : Closed (pass i) := by
    constructor
    · refine ⟨h₀.1,?_⟩
      have p := (law i).1 (fun _ => 0) (fun _ => 0) 1
      have e : axpy (fun _ => 0) (fun _ => 0) 1 = fun _ : Slot n => 0 := by
        funext x; simp [axpy] <;> grind
      rw [e] at p
      grind
    intro f g k hf hg
    refine ⟨h₀.2 _ _ _ hf.1 hg.1,?_⟩
    rw [(law i).1,hf.2,hg.2,Rat.mul_zero,Rat.add_zero]
  have add (i f g c) (hf : hit i f) (hg : pass i g) : hit i (axpy f g c) := by
    refine ⟨h₀.2 _ _ _ hf.1 hg.1,?_⟩
    rw [(law i).1,hg.2,Rat.mul_zero,Rat.add_zero]
    exact hf.2
  have tri : Tri pass hit s (fun i => feature (row T i)) := by
    intro i hi
    refine ⟨⟨square T hi,fun e => ((law i).2.1 i).mp e rfl⟩,
      fun j _ hj => ⟨square T hi,((law j).2.1 i).mpr (by omega)⟩⟩
  obtain ⟨r,F,_,_,len,hf,hz⟩ := clear_tri pass hit closed add s nd _ tri (none::L)
  have empty : r = [] := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (List.length_pos_iff.mpr hn)
    have h := (hf i hi).1
    have e := hz i hi none List.mem_cons_self
    exact h.2 ((law i).2.2 _ e (done _ h.1 e (fun x hx => hz _ hi _ (List.mem_cons_of_mem none hx))))
  rw [empty,List.length_nil,List.length_cons] at len
  omega

end Form
end Erasure.Star

#print axioms Erasure.Star.Form.price
#print axioms Erasure.Star.Form.Cost.bound
