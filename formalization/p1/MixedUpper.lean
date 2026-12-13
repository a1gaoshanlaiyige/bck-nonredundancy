import OrderedUpper
import DirectCharge

/-!
# A log-free, mixed-target upper bound for ordered lists

Every current witness must realize a punctured permutation at its own
test. At each earlier test it realizes a punctured permutation different
from *that earlier test's own word*. Thus all six forbidden patterns
can occur on a single list. Labels need not be distinct. The angular
and side tags are introduced only after the n original diagonal entries
have been cleared from the rational square matrices.
-/

namespace P1

def Mixed (n t : Nat) : Prop :=
  ∃ c : Fin t → Eight (Fin n), ∃ σ : Fin t → Fin n → Bool,
    ∀ i, Q (evaluate (σ i) (c i)) ∧
      ∀ j, j < i → Q (evaluate (σ i) (c j)) ∧
        evaluate (σ i) (c j) ≠ evaluate (σ j) (c j)

theorem Ordered.mixed {n t : Nat} (h : Ordered n t) : Mixed n t := by
  obtain ⟨c,hc⟩ := h
  let σ := fun i => Classical.choose (hc i)
  have hh : ∀ i, evaluate (σ i) (c i) = target ∧
      ∀ j, j < i → P (evaluate (σ i) (c j)) :=
    fun i => Classical.choose_spec (hc i)
  refine ⟨c,σ,fun i => ⟨.inl (hh i).1,fun j hj => ⟨.inr ((hh i).2 j hj),?_⟩⟩⟩
  intro he
  have hp := (hh i).2 j hj
  rw [he,(hh j).1] at hp
  exact target_bad hp

namespace Mixed
open P1.Trace P1.Spread P1.Dynamic P1.Rigid
variable {A : Type} {n t : Nat}

/-- Select nonaligned entries identifying the requested permutation. -/
def pivot : Word → Eight A → A × A
  | (i,j,_,k,l,_,_,_), (x,a,s,b,y,u,_,_) =>
    if i then (if l then (x,y) else (x,u))
    else if j then (if k then (a,b) else (a,u))
    else if k then (b,s) else (y,s)

theorem pivot_mem (τ : Word) (c : Eight A) : pivot τ c ∈ pairs c := by
  rcases τ with ⟨i,j,_,k,l,_,_,_⟩
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  cases i <;> cases j <;> cases k <;> cases l <;> simp [pivot,pairs]

private theorem at_pivot (τ : Word) (σ : A → Bool) (c : Eight A) :
    raw σ (pivot τ c) = raw id (pivot τ (evaluate σ c)) := by
  rcases τ with ⟨i,j,_,k,l,_,_,_⟩
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  cases i <;> cases j <;> cases k <;> cases l <;> rfl

set_option synthInstance.maxSize 1024 in
local instance wordDec : DecidableEq Word := inferInstance

private theorem pivot_table {τ z : Word} (hτ : Q τ) (hz : Q z) :
    raw id (pivot τ z) = (if z = τ then 1 else 0) := by
  rcases hτ with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [raw,pivot,target,digit,Rat.mul_one,Rat.mul_zero]

/-- Keep both symmetry and the actual common sum, not just equality
    between sums. These are linear equations on the original labels. -/
def Laws (c : Eight A) (M : A × A → Rat) :=
  Local c M ∧ (∀ i j, M (i,j) = M (j,i)) ∧
  ∀ j, let (x,a,s,b,y,u,w,v) := c
       M (x,j)+M (a,j)+M (s,j) = M (j,j) ∧
       M (b,j)+M (y,j)+M (u,j) = M (j,j) ∧
       M (x,j)+M (b,j)+M (w,j) = M (j,j) ∧
       M (a,j)+M (y,j)+M (v,j) = M (j,j)

theorem legal {c : Eight A} {σ : A → Bool} (h : Q (evaluate σ c)) :
    Laws c (raw σ) := by
  refine ⟨(raw_valid h).2.1,fun _ _ => Rat.mul_comm _ _,?_⟩
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  intro j
  simp only [Q,P,target,evaluate,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h <;>
    obtain ⟨hx,ha,hs,hb,hy,hu,hw,hv⟩ := h <;>
    cases hj : σ j <;>
    simp [raw,hj,hx,ha,hs,hb,hy,hu,hw,hv,digit,Rat.mul_one,
      Rat.mul_zero,Rat.add_zero,Rat.zero_add]

theorem closed_laws (c : Eight A) : Closed (Laws c) := by
  constructor
  · refine ⟨(closed_local _).1,fun _ _ => rfl,?_⟩
    rcases c with ⟨x,a,s,b,y,u,w,v⟩
    simp [Rat.add_zero]
  · rintro f g k ⟨hf,hs,hr⟩ ⟨hg,ht,hu⟩
    refine ⟨(closed_local _).2 _ _ _ hf hg,?_,?_⟩
    · intro i j
      unfold axpy
      rw [hs i j,ht i j]
    · rcases c with ⟨x,a,s,b,y,u,w,v⟩
      intro j
      specialize hr j; specialize hu j
      unfold axpy
      grind

def Test (c : Eight A) (τ : Word) (v : Rat) (M : A × A → Rat) :=
  Laws c M ∧ M (pivot τ c) = v

theorem stable (c : Eight A) (τ : Word) (v : Rat) (f g : A × A → Rat) (k : Rat)
    (hf : Test c τ v f) (hg : Test c τ 0 g) : Test c τ v (axpy f g k) :=
  ⟨(closed_laws c).2 _ _ _ hf.1 hg.1,by simp [axpy,hf.2,hg.2,Rat.add_zero]⟩

private theorem mixed_rows (h : Mixed n t) :
    ∃ c : Fin t → Eight (Fin n), ∃ τ : Fin t → Word, ∃ M : Fin t → Fin n × Fin n → Rat,
      Tri (fun i => Test (c i) (τ i) 0) (fun i => Test (c i) (τ i) 1)
        (List.finRange t) M := by
  obtain ⟨c,σ,h⟩ := h
  refine ⟨c,fun i => evaluate (σ i) (c i),fun i => raw (σ i),fun i _ =>
    ⟨⟨legal (h i).1,?_⟩,?_⟩⟩
  · dsimp only
    rw [at_pivot,pivot_table (h i).1 (h i).1,if_pos rfl]
  · intro j _ hj
    obtain ⟨hg,hd⟩ := (h i).2 j hj
    refine ⟨legal hg,?_⟩
    dsimp only
    rw [at_pivot,pivot_table (h j).1 hg,if_neg hd]

/-- Compare any ordered version of an undirected nonaligned pair to
    the selected pair. Neither comparison needs an injective clause. -/
private theorem zero_iff {c : Eight A} {M : A × A → Rat}
    (h : Laws c M) (d : ∀ a, M (a,a) = 0)
    (τ : Word) {x y : A} (hz : Neighbor c x y) :
    M (x,y) = 0 ↔ M (pivot τ c) = 0 := by
  have hp := copies h.1 d _ (pivot_mem τ c)
  rcases hz with hz | hz
  · have hv := copies h.1 d _ hz
    grind
  · have hv := copies h.1 d _ hz
    rw [h.2.1 x y]
    grind

theorem partner_unique {c : Fin t → Eight A} {τ : Fin t → Word}
    {r : List (Fin t)} {M : Fin t → A × A → Rat}
    (h : Tri (fun i => Test (c i) (τ i) 0) (fun i => Test (c i) (τ i) 1) r M)
    (d : ∀ i ∈ r, ∀ a, M i (a,a) = 0) : Distinct c r := by
  have rule : ∀ i ∈ r, ∀ j ∈ r, j < i → ∀ x y,
      Neighbor (c i) x y → Neighbor (c j) x y → False := by
    intro i hi j hj ht x y hf hg
    obtain ⟨a,b⟩ := (h i hi).1
    obtain ⟨a',b'⟩ := (h i hi).2 j hj ht
    have hz := (zero_iff a (d i hi) (τ i) hf).mp
      ((zero_iff a' (d i hi) (τ j) hg).mpr b')
    rw [b] at hz
    contradiction
  intro i hi j hj x y hf hg
  have : ¬ i < j := fun e => rule j hj i hi e x y hg hf
  have : ¬ j < i := fun e => rule i hi j hj e x y hf hg
  omega

def paint : Eight A → Eight (A × Bool)
  | (x,a,s,b,y,u,w,v) =>
    ((x,false),(a,false),(s,true),(b,false),(y,false),(u,true),(w,true),(v,true))

def lift (M : A × A → Rat) (p : (A × Bool) × (A × Bool)) := M (p.1.1,p.2.1)

theorem paint_roles (c : Eight A) : Roles Prod.snd (paint c) := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  simp [Roles,paint,corners,sides]

private theorem forget_pair {c : Eight A} {a b : A × Bool}
    (h : (a,b) ∈ pairs (paint c)) : (a.1,b.1) ∈ pairs c := by
  rcases c with ⟨x,k,s,r,y,u,w,v⟩
  simp only [paint,pairs,List.mem_cons,Prod.mk.injEq,
    List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h.1,h.2,pairs]

theorem paint_distinct {c : Fin t → Eight A} {r : List (Fin t)} (h : Distinct c r) :
    Distinct (fun i => paint (c i)) r := by
  intro i hi j hj x y hf hg
  apply h i hi j hj x.1 y.1
  · exact hf.imp forget_pair forget_pair
  · exact hg.imp forget_pair forget_pair

private theorem lift_pivot (τ : Word) (c : Eight A) (M : A × A → Rat) :
    lift M (pivot τ (paint c)) = M (pivot τ c) := by
  rcases τ with ⟨i,j,_,k,l,_,_,_⟩
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  cases i <;> cases j <;> cases k <;> cases l <;> rfl

theorem balanced_lift {c : Eight A} {M : A × A → Rat} (h : Laws c M)
    (d : ∀ a, M (a,a) = 0) : Tight (paint c) (lift M) := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  intro j
  have hl := h.2.2 j.1
  simp only [d] at hl
  constructor
  · exact hl
  · simp only [Balanced,paint,lift]
    rw [h.2.1 j.1 x,h.2.1 j.1 a,h.2.1 j.1 s,h.2.1 j.1 b,
      h.2.1 j.1 y,h.2.1 j.1 u,h.2.1 j.1 w,h.2.1 j.1 v]
    exact hl

private theorem paint_nodup (l : List A) (h : l.Nodup) :
    (cart l [false,true]).Nodup := by
  induction l with
  | nil => simp [cart]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    change ((a,false)::(a,true)::cart l [false,true]).Nodup
    simp only [List.nodup_cons,List.mem_cons,cart_mem,ha,Prod.mk.injEq]
    simp [ih hl]

/-- n diagonal losses, 2n possible peeled labels, and (2n)^2
    pair coordinates each charged at most 6^4 = 1296. -/
theorem finite (h : Mixed n t) (d : Nat) :
    d^2 * (t - n - 2*n*d) ≤ 5184*n^2 := by
  obtain ⟨c,τ,V,hv⟩ := mixed_rows h
  let l := List.finRange n
  obtain ⟨r,U,hn,_,hl,ht,hz⟩ := clear_tri
    (fun i => Test (c i) (τ i) 0) (fun i => Test (c i) (τ i) 1)
    (fun i => ⟨⟨(closed_laws _).1,rfl⟩,stable _ _ _⟩) (fun i => stable _ _ _)
    (List.finRange t) (Ordered.indices t) V hv (l.map fun a => (a,a))
  have hd : ∀ i ∈ r, ∀ a, U i (a,a) = 0 :=
    fun i hi a => hz i hi _ (List.mem_map.mpr ⟨a,List.mem_finRange _,rfl⟩)
  let g := fun i => paint (c i)
  let p := fun i => pivot (τ i) (g i)
  let L := cart l [false,true]
  have fit : Fit g p r := fun i _ => pairs_mem (pivot_mem (τ i) (g i))
  have covered : Covers g L r := by
    intro i hi z _
    exact (cart_mem _ _ _ _).mpr ⟨List.mem_finRange _,by cases z.2 <;> simp⟩
  have ht' : Tri (fun i => Before (g i) (p i)) (fun i => Here (g i) (p i)) r
      (fun j => lift (U j)) := by
    intro i hi
    obtain ⟨a,b⟩ := ht i hi
    refine ⟨⟨balanced_lift a.1 (hd i hi),(lift_pivot _ _ _).trans a.2⟩,?_⟩
    intro j hj he
    obtain ⟨hlaw,hzero⟩ := b j hj he
    exact ⟨balanced_lift hlaw (hd i hi),(lift_pivot _ _ _).trans hzero⟩
  have hp := Rigid.packed (d:=d) g p _ L r (paint_nodup _ (Ordered.indices n)) hn
    covered (paint_distinct (partner_unique ht hd)) fit (fun i _ => paint_roles (c i)) ht'
  simp only [L,l,List.length_map,cart_length,List.length_finRange,List.length_cons,
    List.length_nil] at hl hp
  rw [show n*2*(n*2)*1296=5184*n^2 by grind, Nat.mul_comm n 2] at hp
  rw [Nat.pow_two d]
  apply Nat.le_of_add_le_add_left (a:=(d*d)*(2*n*d))
  by_cases he : 2*n*d ≤ t-n
  · rw [←Nat.mul_add, Nat.add_sub_of_le he]
    exact Nat.le_trans (Nat.mul_le_mul_left (d*d) (by omega : t-n ≤ r.length)) hp
  · rw [Nat.sub_eq_zero_of_le (by omega : t-n ≤ 2*n*d), Nat.mul_zero,Nat.add_zero]
    exact Nat.le_add_right _ _

/-- Choose the degree threshold by integer division. -/
theorem shifted (h : Mixed n t) : (t-3*n)^3 ≤ 139968*n^4 := by
  by_cases hn : n = 0
  · subst n
    have := finite h 1
    simpa using this
  let d := t / (3*n)
  have hu : 3*n*d ≤ t := Nat.mul_div_le _ _
  have hl : t < 3*n*d + 3*n := by
    rw [←Nat.mul_succ]
    exact Nat.lt_mul_div_succ _ (by omega)
  have he : 3*n*d = 3*(n*d) := by grind
  have he' : 2*n*d = 2*(n*d) := by grind
  calc
    (t-3*n)^3 = (t-3*n)^2*(t-3*n) := Nat.pow_succ _ _
    _ ≤ (3*n*d)^2 * (3*(t-n-2*n*d)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
    _ = (27*n^2) * (d^2 * (t-n-2*n*d)) := by grind
    _ ≤ (27*n^2) * (5184*n^2) := Nat.mul_le_mul_left _ (finite h d)
    _ = 139968*n^4 := by grind

theorem upper (h : Mixed n t) : t^3 ≤ 55^3 * n^4 := by
  by_cases ht : t ≤ 55*n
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
      _ ≤ (55*(t-3*n))^3 := Nat.pow_le_pow_left (by omega) _
      _ = 55^3 * (t-3*n)^3 := Nat.mul_pow _ _ _
      _ ≤ 55^3 * (52^3 * n^4) := Nat.mul_le_mul_left _
        (Nat.le_trans (shifted h) (Nat.mul_le_mul_right _ (by decide)))
      _ = 52^3 * (55^3 * n^4) := by grind

end Mixed

theorem Ordered.no_log {n t : Nat} (h : Ordered n t) : t^3 ≤ 55^3*n^4 :=
  h.mixed.upper

theorem Relative.no_log {n t : Nat} (h : Relative n t) : t^3 ≤ 55^3*n^4 :=
  h.ordered.no_log

end P1

#print axioms P1.Mixed.partner_unique
#print axioms P1.Mixed.balanced_lift
#print axioms P1.Mixed.finite
#print axioms P1.Mixed.shifted
#print axioms P1.Mixed.upper
#print axioms P1.Ordered.no_log
#print axioms P1.Relative.no_log
