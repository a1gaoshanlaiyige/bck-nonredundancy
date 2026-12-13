import Counts
import MatrixTrace

/-!
# A local certificate for the erased-one predicate

The 14 pairs below are ordered representatives of the nonaligned pairs in
the eight retained positions. Any such product represents one of the six
permutation indicators. After the diagonal entries have been cleared, it
is the target product up to sign. We also check a rational-linear
spreading property without centering the coordinates.
-/

namespace P1.Spread
open P1.Trace
variable {A I : Type}

def slots : Eight A → List A
  | (x,a,s,b,y,u,w,v) => [x,a,s,b,y,u,w,v]

def pairs : Eight A → List (A × A)
  | (x,a,s,b,y,u,w,v) =>
    [(x,y),(a,b),(x,u),(x,v),(u,v),(y,s),(y,w),(s,w),
     (a,u),(a,w),(u,w),(b,s),(b,v),(s,v)]

def key : Eight A → A × A
  | (x,_,_,_,y,_,_,_) => (x,y)

/-- Equal sums on the four unerased lines, with no condition on the
    magnitude of that common sum. -/
def Flow (c : Eight A) (f : A → Rat) : Prop :=
  let (x,a,s,b,y,u,w,v) := c
  let e := f x + f a + f s
  e = f b + f y + f u ∧ e = f x + f b + f w ∧ e = f a + f y + f v

def Tensor (c : Eight A) (M : A × A → Rat) : Prop :=
  ∀ j, Flow c (fun i => M (i,j)) ∧ Flow c (fun i => M (j,i))

/-- Linear identities valid on every legal assignment's square. -/
def Local (c : Eight A) (M : A × A → Rat) : Prop :=
  let (x,a,s,b,y,u,w,v) := c
  M (x,x) = M (x,y) + M (x,u) ∧
  M (y,y) = M (x,y) + M (y,s) ∧
  M (u,u) = M (x,u) + M (a,u) ∧
  M (s,s) = M (y,s) + M (b,s) ∧
  M (a,a) = M (a,b) + M (a,u) ∧
  M (x,v) = M (x,u) ∧ M (u,v) = M (x,u) ∧
  M (y,w) = M (y,s) ∧ M (s,w) = M (y,s) ∧
  M (a,w) = M (a,u) ∧ M (u,w) = M (a,u) ∧
  M (b,v) = M (b,s) ∧ M (s,v) = M (b,s)

theorem closed_tensor (c : Eight A) : Closed (Tensor c) := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  constructor
  · intro j; simp [Flow]
  · intro f g k hf hg j
    specialize hf j; specialize hg j
    simp only [Flow,axpy] at *
    grind

theorem closed_local (c : Eight A) : Closed (Local c) := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  constructor
  · simp [Local,Rat.add_zero]
  · intro f g k hf hg
    simp only [Local,axpy] at *
    grind

theorem closed_all (c : I → Eight A) (s : List I) :
    Closed (fun M => ∀ i ∈ s, Tensor (c i) M ∧ Local (c i) M) :=
  ⟨fun _ _ => ⟨(closed_tensor _).1,(closed_local _).1⟩,
    fun f g k hf hg i hi =>
      ⟨(closed_tensor _).2 f g k (hf i hi).1 (hg i hi).1,
       (closed_local _).2 f g k (hf i hi).2 (hg i hi).2⟩⟩

def digit (b : Bool) : Rat := if b then 1 else 0

def raw (σ : A → Bool) := fun p : A × A => digit (σ p.1) * digit (σ p.2)

theorem raw_valid {σ : A → Bool} {c : Eight A} (h : Q (evaluate σ c)) :
    Tensor c (raw σ) ∧ Local c (raw σ) ∧
      (evaluate σ c = target → raw σ (key c) = 1) ∧
      (P (evaluate σ c) → raw σ (key c) = 0) := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  simp only [Q,P,target,evaluate,Prod.mk.injEq] at h
  simp only [Tensor,raw,Local,key,Flow,P,target,evaluate,Prod.mk.injEq]
  rcases h with h|h|h|h|h|h <;>
    obtain ⟨hx,ha,hs,hb,hy,hu,hw,hv⟩ := h <;>
    simp [hx,ha,hs,hb,hy,hu,hw,hv,digit,Rat.one_mul,Rat.mul_one,
      Rat.mul_zero,Rat.zero_mul,Rat.add_zero,Rat.zero_add]

theorem copies {c : Eight A} {M : A × A → Rat}
    (h : Local c M) (hz : ∀ a, M (a,a) = 0)
    (z : A × A) (he : z ∈ pairs c) :
    M z = M (key c) ∨ M z = -M (key c) := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  simp only [Local,hz] at h
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at he
  simp only [key]
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> grind

/-- Thus removing at most n rows ensures global pair uniqueness,
    even across different position pairs. -/
theorem pair_unique {r : List I} {c : I → Eight A} {V : I → A × A → Rat}
    (hp : Minor r V (fun i => key (c i)))
    (hv : ∀ i ∈ r, ∀ j ∈ r, Local (c j) (V i))
    (hz : ∀ i ∈ r, ∀ a, V i (a,a) = 0)
    (i : I) (hi : i ∈ r) (j : I) (hj : j ∈ r)
    (z : A × A) (he : z ∈ pairs (c i)) (he' : z ∈ pairs (c j)) : i=j := by
  by_cases h : i=j
  · exact h
  have x := copies (hv i hi i hi) (hz i hi) z he
  have y := copies (hv i hi j hj) (hz i hi) z he'
  have x' : V i (key (c i)) = 1 := hp.1 _ hi
  have y' : V i (key (c j)) = 0 := hp.2 _ hi _ hj h
  grind

set_option synthInstance.maxSize 3000 in
/-- Every set containing no nonaligned pair lies in a single line.
    Here 'true' means outside the set. -/
private theorem lines : ∀ x a s b y u w v : Bool,
    (x ∨ y) → (a ∨ b) → (x ∨ u) → (x ∨ v) → (u ∨ v) →
    (y ∨ s) → (y ∨ w) → (s ∨ w) → (a ∨ u) → (a ∨ w) →
    (u ∨ w) → (b ∨ s) → (b ∨ v) → (s ∨ v) →
    (b ∧ y ∧ u ∧ w ∧ v) ∨ (x ∧ a ∧ s ∧ w ∧ v) ∨
    (x ∧ a ∧ s ∧ b ∧ y ∧ u) ∨ (a ∧ s ∧ y ∧ u ∧ v) ∨
    (x ∧ s ∧ b ∧ u ∧ w) ∨ (x ∧ a ∧ b ∧ y ∧ w ∧ v) := by decide

def Small (r x : Rat) := -r < x ∧ x < r

open Classical in
private theorem concentrated (c : Eight A) (f : A → Rat) (r : Rat)
    (hf : Flow c f) (hr : 0 < r)
    (h : ∀ z ∈ pairs c, Small r (3*f z.1) ∨ Small r (3*f z.2)) :
    ∀ i ∈ slots c, Small r (f i) := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  let t := fun j => decide (Small r (3*f j))
  have h' : ∀ z ∈ pairs (x,a,s,b,y,u,w,v), t z.1 ∨ t z.2 := by
    simpa only [t, decide_eq_true_eq] using h
  simp only [pairs,List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true,and_true] at h'
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄⟩ := h'
  have hc := lines (t x) (t a) (t s) (t b) (t y) (t u) (t w) (t v)
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄
  clear h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h
  simp only [t,decide_eq_true_eq,Small] at hc
  simp only [Flow] at hf
  simp only [slots,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,Small]
  rcases hc with h|h|h|h|h|h <;> grind (splits := 30)

theorem spread {c : Eight A} {f : A → Rat} {r : Rat}
    (hf : Flow c f) (hr : 0 < r) {i : A} (hi : i ∈ slots c)
    (ht : ¬ Small r (f i)) :
    ∃ z ∈ pairs c, ¬Small r (3*f z.1) ∧ ¬Small r (3*f z.2) := by
  apply Classical.byContradiction
  intro he
  apply ht
  apply concentrated c f r hf hr _ i hi
  intro z hz
  exact Classical.or_iff_not_imp_left.mpr fun h =>
    Classical.byContradiction fun h' => he ⟨z,hz,h,h'⟩

theorem slots_length (c : Eight A) : (slots c).length = 8 := rfl

theorem key_mem (c : Eight A) : (key c).1 ∈ slots c ∧ (key c).2 ∈ slots c := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  simp [slots,key]

theorem pairs_mem {c : Eight A} {z : A × A} (h : z ∈ pairs c) :
    z.1 ∈ slots c ∧ z.2 ∈ slots c := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slots]

end P1.Spread
