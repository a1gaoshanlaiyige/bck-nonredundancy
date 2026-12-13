import StarBudget

/-!
# Coordinates on an exact-one star

The centre controls all arms. Away from the centre each arm is a
complementary pair. At most one exceptional label is allowed; one
complete line on which it occurs determines its value on all but
one witness. We work on the zero row and singleton rows even when
they occur only locally, as restrictions of two-arm witnesses.
-/

namespace Erasure.Star

open Latin P1.Spread
variable {k : Nat}

inductive Arm (k : Nat) where
  | centre
  | onBit (i : Fin k)
  | offBit (i : Fin k)

abbrev Bits (k : Nat) := Fin k → Bool

def origin : Bits k := fun _ => false

def single (i : Fin k) : Bits k := fun j => decide (j = i)

def support (b : Bits k) : List (Fin k) := (List.finRange k).filter b

theorem support_iff (b : Bits k) (i : Fin k) : i ∈ support b ↔ b i = true := by
  simp [support,List.mem_finRange]

private theorem wt_zero (l : List (Fin k)) : wt l (fun _ => false) = 0 := by
  induction l <;> simp_all [wt]

private theorem wt_coordinate (l : List (Fin k)) (nd : l.Nodup) (i : Fin k) :
    wt l (fun j => decide (i = j)) = (decide (i ∈ l)).toNat := by
  induction l with
  | nil => simp [wt]
  | cons j l ih =>
    obtain ⟨hj,nd⟩ := List.nodup_cons.mp nd
    specialize ih nd
    rw [wt,List.map_cons,List.sum_cons]
    unfold wt at ih
    rw [ih]
    by_cases eq : i = j
    · simp [eq,hj]
    simp [eq]

namespace Arm

def val : Arm k → Bool → Bits k → Bool
  | centre, z, _ => z
  | onBit i, z, b => (!z) && b i
  | offBit i, z, b => (!z) && !b i

def refs : Arm k → List (Fin k)
  | centre => []
  | onBit i | offBit i => [i]

theorem size (a : Arm k) : a.refs.length ≤ 1 := by cases a <;> simp [refs]

theorem copy (a : Arm k) {b d : Bits k} (eq : ∀ i ∈ a.refs, b i = d i) :
    a.val false b = a.val false d := by
  cases a with
  | centre => rfl
  | onBit i => simp [val,eq i (by simp [refs])]
  | offBit i => simp [val,eq i (by simp [refs])]

theorem high (a : Arm k) (b : Bits k) : a.val true b = a.val true origin := by
  cases a <;> rfl

theorem affine (a : Arm k) (b : Bits k) :
    Aff (support b) (a.val false origin)
      (fun i => a.val false (single i)) (a.val false b) := by
  have main (i : Fin k) :
      Aff (support b) false (fun j => decide (i = j)) (b i) := by
    have nd : (support b).Nodup := (P1.Ordered.indices k).sublist List.filter_sublist
    simp [Aff,wt_coordinate _ nd,support_iff]
  cases a with
  | centre => simp [Aff,val,wt_zero]
  | onBit i => exact main i
  | offBit i => exact (main i).flip

end Arm

inductive Rule (k : Nat) where
  | zero
  | wire (a b : Arm k)

namespace Rule

def val : Rule k → Bool → Bits k → Bool
  | zero, _, _ => false
  | wire a b, z, u => !(a.val z u || b.val z u)

def ok : Rule k → Bool → Bits k → Prop
  | zero, _, _ => True
  | wire a b, z, u => one (a.val z u) (b.val z u) ((wire a b).val z u)

def refs : Rule k → List (Fin k)
  | zero => []
  | wire a b => a.refs ++ b.refs

theorem size (r : Rule k) : r.refs.length ≤ 2 := by
  cases r with
  | zero => simp [refs]
  | wire a b =>
    rw [refs,List.length_append]
    have := a.size
    have := b.size
    omega

theorem high (r : Rule k) (v : Bits k) : r.val true v = r.val true origin := by
  cases r with
  | zero => rfl
  | wire a b => rw [val,val,a.high v,b.high v]

theorem copy (r : Rule k) {b d : Bits k} (eq : ∀ i ∈ r.refs, b i = d i) :
    r.val false b = r.val false d ∧ (r.ok false b ↔ r.ok false d) := by
  cases r with
  | zero => exact ⟨rfl,Iff.rfl⟩
  | wire a c =>
    have ha : a.val false b = a.val false d :=
      a.copy fun i hi => eq i (List.mem_append.mpr (Or.inl hi))
    have hc : c.val false b = c.val false d :=
      c.copy fun i hi => eq i (List.mem_append.mpr (Or.inr hi))
    simp [val,ok,ha,hc]

theorem affine (r : Rule k) {v : Bits k} (o : r.ok false origin)
    (s : ∀ i, r.ok false (single i)) (w : r.ok false v) :
    Aff (support v) (r.val false origin) (fun i => r.val false (single i)) (r.val false v) := by
  cases r with
  | zero => simp [val,Aff,wt_zero]
  | wire a b => exact (a.affine v).third (b.affine v) o s w

theorem clear (r : Rule k) (i : Fin k) (ho : r.ok false origin)
    (hs : ∀ j, r.ok false (single j)) (eo : r.val false origin = false)
    (ei : r.val false (single i) = true) : r.val true origin = false := by
  cases r with
  | zero => rfl
  | wire a b =>
    cases a <;> cases b <;>
      simp [val,ok,one,Arm.val,origin,single] at ho eo ei ⊢
    · rename_i j l
      have hne : l ≠ j := by omega
      specialize hs j
      simp [ok,one,val,Arm.val,single,hne] at hs
    · rename_i j l
      have hne : j ≠ l := by omega
      specialize hs l
      simp [ok,one,val,Arm.val,single,hne] at hs

end Rule

abbrev Tag (k : Nat) := Option (Arm k)

def project (x : Tag k) (z : Bool) (b : Bits k) (e : Bool) :=
  match x with
  | none => e
  | some a => a.val z b

def refs (x : Tag k) :=
  match x with
  | none => []
  | some a => a.refs

theorem refs_size (x : Tag k) : (refs x).length ≤ 1 := by
  cases x with
  | none => simp [refs]
  | some a => exact a.size

variable {n : Nat}

def read (q : Fin n → Tag k) (r : Rule k) (z : Bool) (b : Bits k) :=
  fun x => project (q x) z b (r.val z b)

theorem read_high (q : Fin n → Tag k) (r : Rule k) (b : Bits k) :
    read q r true b = read q r true origin := by
  funext x
  dsimp only [read]
  cases q x with
  | none => exact r.high b
  | some a => exact a.high b

theorem read_copy (q : Fin n → Tag k) (r : Rule k) {v b : Bits k} {x : Fin n}
    (he : r.val false v = r.val false b)
    (eq : ∀ i ∈ refs (q x), v i = b i) :
    read q r false v x = read q r false b x := by
  dsimp only [read]
  cases ht : q x with
  | none => exact he
  | some a =>
    rw [ht] at eq
    exact a.copy eq

theorem read_low (q : Fin n → Tag k) {r : Rule k} {v : Bits k}
    (ho : r.ok false origin) (hs : ∀ i, r.ok false (single i)) (hw : r.ok false v) :
    Interp (support v) (read q r false origin) (fun i => read q r false (single i))
      (read q r false v) := by
  intro x
  dsimp only [read]
  cases q x with
  | none => exact r.affine ho hs hw
  | some a => exact a.affine v

theorem read_compatible (q : Fin n → Tag k) {r : Rule k}
    (ho : r.ok false origin) (hs : ∀ i, r.ok false (single i)) :
    TopLaw (read q r false origin) (fun i => read q r false (single i))
      (read q r true origin) := by
  constructor
  · intro i x
    dsimp only [read]
    cases q x with
    | none => exact r.clear i ho hs
    | some a => cases a <;> simp [project,Arm.val,origin]
  intro i
  refine ⟨r.val false (single i),?_⟩
  intro x
  dsimp only [read]
  cases q x with
  | none => exact fun _ _ => rfl
  | some a => cases a <;> simp [project,Arm.val,origin]

end Erasure.Star

#print axioms Erasure.Star.read_low
#print axioms Erasure.Star.read_compatible
