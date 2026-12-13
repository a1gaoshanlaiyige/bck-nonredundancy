import Erasure
import CrossLines

/-!
# Centered coordinates and homogeneous quadratic tests

A bit is sent to −1 or 2. Each complete line of three then has
zero sum exactly when it contains a single one; its squared norm
is then 6. For two entries s,u the value s²+su+u² on centered bits
is 3 except at the pair (2,2). This makes the remaining exclusion
test homogeneous, without a constant feature.
-/

namespace Erasure

open Forest
open P1 (Eight evaluate)
open P1.Dynamic P1.Trace

variable {A : Type} {t n : Nat}

def code (b : Bool) : Rat := if b then 2 else -1

def lift (σ : A → Bool) (x : A) := code (σ x)

def Lines : Eight A → (A → Rat) → Prop
  | (x,a,s,b,y,u,w,v), f =>
    f x + f a + f s = 0 ∧ f b + f y + f u = 0 ∧
    f x + f b + f w = 0 ∧ f a + f y + f v = 0

def squareRow (f : A → Rat) (p : A × A) : Rat := f p.1 * f p.2

def Test : Eight A → (A × A → Rat) → Prop
  | (x,a,s,_,_,u,_,_), M =>
    2*(M (s,s) + M (s,u) + M (u,u)) = M (x,x) + M (a,a) + M (s,s)

private def bit (x : Bool) : Nat := if x then 1 else 0

private def one (x y z : Bool) := bit x + bit y + bit z = 1

private theorem center_one (x y z : Bool) :
    one x y z ↔ code x + code y + code z = 0 := by
  cases x <;> cases y <;> cases z <;> simp [one,bit,code] <;> grind

set_option synthInstance.maxSize 2048 in
private theorem table : ∀ x a s b y u w v : Bool,
    P1.Q (x,a,s,b,y,u,w,v) ↔
    (one x a s ∧ one b y u ∧ one x b w ∧ one a y v) ∧ ¬(s = true ∧ u = true) := by
  unfold one
  decide

private theorem eq_test : ∀ x a s u : Bool,
    code x + code a + code s = 0 →
    (2*(code s*code s + code s*code u + code u*code u) =
        code x*code x + code a*code a + code s*code s ↔ ¬(s = true ∧ u = true)) := by
  intro x a s u
  cases x <;> cases a <;> cases s <;> cases u <;> simp [code] <;> grind

theorem test_iff (c : Eight A) (σ : A → Bool) :
    P1.Q (evaluate σ c) ↔ Lines c (lift σ) ∧ Test c (squareRow (lift σ)) := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  simp only [evaluate,table,center_one,Lines,lift,Test,squareRow]
  exact ⟨fun h => ⟨h.1,(eq_test _ _ _ _ h.1.1).mpr h.2⟩,
         fun h => ⟨h.1,(eq_test _ _ _ _ h.1.1).mp h.2⟩⟩

theorem lines_closed (c : Eight A) : Closed (Lines c) := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  constructor
  · simp [Lines,Rat.add_zero]
  · intro f g k hf hg
    simp only [Lines,axpy] at *
    grind

theorem test_closed (c : Eight A) : Closed (Test c) := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  constructor
  · simp [Test,Rat.add_zero,Rat.mul_zero]
  · intro f g k hf hg
    simp only [Test,axpy] at *
    grind

theorem fails_add {S : (A → Rat) → Prop} (h : Closed S)
    (f g : A → Rat) (k : Rat) (hf : ¬S f) (hg : S g) : ¬S (axpy f g k) := by
  intro e
  have he : axpy (axpy f g k) g (-k) = f := by funext z; unfold axpy; grind
  exact hf (he ▸ h.2 _ _ (-k) e hg)

structure Ready (n t : Nat) where
  clause : Fin t → Eight (Fin n)
  row : Fin t → Fin n → Rat
  live : ∀ i x, row i x ≠ 0
  lines : ∀ i j, j ≤ i → Lines (clause j) (row i)
  hits : ∀ i, ¬Test (clause i) (squareRow (row i))
  pass : ∀ i j, j < i → Test (clause j) (squareRow (row i))

private theorem exceptions (r : List (Fin t)) (hr : r.Nodup)
    (c : Fin t → Eight (Fin n)) (σ : Fin t → Fin n → Bool)
    (hx : ∀ i ∈ r, ¬ Lines (c i) (lift (σ i)))
    (hy : ∀ i j, j < i → P1.Q (evaluate (σ i) (c j))) :
    r.length ≤ n := by
  have ht : Tri (fun i => Lines (c i)) (fun i f => ¬Lines (c i) f)
      r (fun i => lift (σ i)) := by
    intro i hi
    exact ⟨hx i hi,fun j _ he => ((test_iff _ _).mp (hy _ _ he)).1⟩
  obtain ⟨s,V,_,_,hl,hv,hz⟩ :=
    clear_tri _ _ (fun i => lines_closed (c i)) (fun i => fails_add (lines_closed (c i)))
      r hr _ ht (List.finRange n)
  have hs : s = [] := by
    apply Classical.byContradiction
    intro he
    let i := s.get ⟨0,List.length_pos_iff.mpr he⟩
    have hi : i ∈ s := s.get_mem _
    have hm := (hv i hi).1
    have eq : V i = fun _ => 0 := funext fun j => hz i hi _ (List.mem_finRange _)
    rw [eq] at hm
    exact hm (lines_closed _).1
  simpa [hs] using hl

theorem sorted (t : Nat) : (List.finRange t).Pairwise (fun x y => x < y) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj he
  rw [List.getElem_finRange,List.getElem_finRange]
  exact he

/-- Discard at most n indices, keeping the original order. All remaining
    rows satisfy the full line equations up to and including their own test. -/
theorem Chain.ready {m : Fin t → Mode} (h : Chain n t m) :
    ∃ k, t ≤ k+n ∧ Nonempty (Ready n k) := by
  classical
  obtain ⟨c,σ,_,hx,hy⟩ := h.toQ
  let ok := fun i => decide (Lines (c i) (lift (σ i)))
  let l := (List.finRange t).filter ok
  let r := (List.finRange t).filter fun i => !(ok i)
  have he : l.length + r.length = t := by
    simpa using (List.filter_append_perm ok (List.finRange t)).length_eq
  have hg : ∀ i ∈ l, Lines (c i) (lift (σ i)) :=
    fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  have hb : ∀ i ∈ r, ¬Lines (c i) (lift (σ i)) := by
    intro i hi
    simpa only [ok,Bool.not_eq_true',decide_eq_false_iff_not] using
      (List.mem_filter.mp hi).2
  have hs := exceptions r ((P1.Ordered.indices t).sublist List.filter_sublist) c σ hb hy
  have hn : l.Pairwise (fun x y => x < y) := (sorted t).filter _
  have sub (i j : Fin l.length) (hj : j < i) :
      Lines (c (l.get j)) (lift (σ (l.get i))) ∧
      Test (c (l.get j)) (squareRow (lift (σ (l.get i)))) :=
    (test_iff _ _).mp (hy _ _ (List.pairwise_iff_getElem.mp hn j.val i.val j.isLt i.isLt hj))
  refine ⟨l.length,by omega,⟨⟨fun i => c (l.get i),fun i => lift (σ (l.get i)),
    ?_,?_,?_,fun i j hj => (sub i j hj).2⟩⟩⟩
  · intro i x
    change code (σ (l.get i) x) ≠ 0
    unfold code
    split <;> decide
  · intro i j hj
    by_cases h' : j = i
    · subst j; exact hg _ (l.get_mem i)
    · exact (sub i j (by omega)).1
  · intro i hi
    exact hx (l.get i) ((test_iff _ _).mpr ⟨hg _ (l.get_mem i),hi⟩)

namespace Ready

variable (d : Ready n t)

/-- All linear equations available at the time of a given test.
    There is deliberately no condition on future clauses. -/
def before (j : Fin t) (f : Fin n → Rat) : Prop :=
  ∀ k, k ≤ j → Lines (d.clause k) f

theorem narrow {i j : Fin t} (h : j ≤ i) {f : Fin n → Rat} (hf : d.before i f) :
    d.before j f := fun k hk => hf _ (by omega)

theorem closed (j : Fin t) : Closed (d.before j) :=
  ⟨fun _ _ => (lines_closed _).1,
    fun _ _ _ hf hg k hk => (lines_closed _).2 _ _ _ (hf k hk) (hg k hk)⟩

abbrev Mat (n : Nat) := Fin n × Fin n → Rat

structure Form (j : Fin t) (M : Mat n) : Prop where
  sym : ∀ a b, M (a,b) = M (b,a)
  col : ∀ a, d.before j (fun x => M (x,a))

def Pass (j : Fin t) (M : Mat n) := d.Form j M ∧ Test (d.clause j) M

def Hit (j : Fin t) (M : Mat n) := d.Form j M ∧ ¬Test (d.clause j) M

theorem form_closed (j : Fin t) : Closed (d.Form j) := by
  constructor
  · exact ⟨fun _ _ => rfl,fun _ => (d.closed _).1⟩
  · intro f g k hf hg
    refine ⟨?_,fun x => (d.closed j).2 _ _ k (hf.col x) (hg.col x)⟩
    intro a b
    simp only [axpy]
    rw [hf.sym a b,hg.sym a b]

theorem pass_closed (j : Fin t) : Closed (d.Pass j) :=
  ⟨⟨(d.form_closed j).1,(test_closed _).1⟩,
    fun f g k hv hu =>
      ⟨(d.form_closed j).2 f g k hv.1 hu.1,(test_closed _).2 f g k hv.2 hu.2⟩⟩

theorem stable (j : Fin t) (f g : Mat n) (k : Rat) (hf : d.Hit j f) (hg : d.Pass j g) :
    d.Hit j (axpy f g k) :=
  ⟨(d.form_closed j).2 f g k hf.1 hg.1,fails_add (test_closed _) _ _ _ hf.2 hg.2⟩

theorem tri : Tri d.Pass d.Hit (List.finRange t) (fun i => squareRow (d.row i)) := by
  intro i _
  have form (j : Fin t) (hj : j ≤ i) : d.Form j (squareRow (d.row i)) := by
    refine ⟨fun _ _ => Rat.mul_comm _ _,?_⟩
    intro x k hk
    have h := d.lines i k (by omega)
    have h' := (lines_closed (d.clause k)).2 _ _ (d.row i x)
      (lines_closed (d.clause k)).1 h
    have hEq : (fun y => squareRow (d.row i) (y,x)) =
        axpy (fun _ => 0) (d.row i) (d.row i x) := by
      funext y
      simp only [squareRow,axpy,Rat.zero_add,Rat.mul_comm]
    rw [hEq]
    exact h'
  exact ⟨⟨form i (Fin.le_refl _),d.hits i⟩,
    fun j _ hj => ⟨form j (by omega),d.pass i j hj⟩⟩

end Ready
end Erasure

#print axioms Erasure.test_iff
#print axioms Erasure.Chain.ready
#print axioms Erasure.Ready.tri
