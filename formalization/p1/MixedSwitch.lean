import MixedUpper
import OrderedSwitch

/-!
# Arbitrary subpredicates behind a switch

Each test has its own set of accepted words when the switch is off.
Turning it on accepts exactly the punctured permutations. The tests
and their switch labels all draw on the same n Boolean variables.
-/

namespace P1

def Gate (allow : Word → Prop) (z : Word) (b : Bool) : Prop :=
  Q z ∧ (allow z ∨ b = true)

def MixedSwitch (n t : Nat) : Prop :=
  ∃ w : Fin t → Eight (Fin n), ∃ s : Fin t → Fin n, ∃ a : Fin t → Word → Prop,
    ∀ i, ∃ σ : Fin n → Bool, ¬ Gate (a i) (evaluate σ (w i)) (σ (s i)) ∧
      ∀ j, j < i → Gate (a j) (evaluate σ (w j)) (σ (s j))

namespace MixedSwitch
variable {n t : Nat}

private theorem constant_bad (b : Bool) (w : Eight (Fin n)) :
    ¬Q (evaluate (fun _ => b) w) := by
  rcases w with ⟨x,a,s,y,z,u,r,v⟩
  change ¬Q (b,b,b,b,b,b,b,b)
  cases b <;> simp [Q,P,target]

private theorem nonzero (h : MixedSwitch n t) :
    ∃ w : Fin t → Eight (Fin n), ∃ s : Fin t → Fin n, ∃ a : Fin t → Word → Prop,
      ∃ σ : Fin t → Fin n → Bool,
      ∀ i, (∃ a, σ i a = true) ∧ ¬ Gate (a i) (evaluate (σ i) (w i)) (σ i (s i)) ∧
        ∀ j, j < i → Gate (a j) (evaluate (σ i) (w j)) (σ i (s j)) := by
  obtain ⟨w,s,a,hf⟩ := h
  have hx : ∀ i, ∃ σ : Fin n → Bool, (∃ a, σ a = true) ∧
      ¬ Gate (a i) (evaluate σ (w i)) (σ (s i)) ∧
      ∀ j, j < i → Gate (a j) (evaluate σ (w j)) (σ (s j)) := by
    intro i
    obtain ⟨σ,hr,hp⟩ := hf i
    by_cases he : ∃ a, σ a = true
    · exact ⟨σ,he,hr,hp⟩
    · have hz : σ = fun _ => false :=
        funext fun a => (Bool.not_eq_true _).mp fun e => he ⟨a,e⟩
      subst σ
      exact ⟨fun _ => true,⟨(s i),rfl⟩,fun e => constant_bad true _ e.1,
        fun j hj => (constant_bad false _ (hp j hj).1).elim⟩
  exact ⟨w,s,a,
    fun i => Classical.choose (hx i),fun i => Classical.choose_spec (hx i)⟩

set_option synthInstance.maxSize 1024 in
local instance wordDec : DecidableEq Word := inferInstance

private theorem sorted (m : Nat) : (List.finRange m).Pairwise (fun x y => x < y) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj he
  rw [List.getElem_finRange,List.getElem_finRange]
  exact he

private theorem split_length {U : Type} (p : U → Bool) (l : List U) :
    (l.filter p).length + (l.filter fun x => !(p x)).length = l.length := by
  simpa using (List.filter_append_perm p l).length_eq

private theorem group (l : List (Fin t)) (hl : l.Pairwise (fun x y => x < y))
    (w : Fin t → Eight (Fin n)) (σ : Fin t → Fin n → Bool) (s : Fin t → Fin n)
    (a : Fin t → Word → Prop)
    (hσ : ∀ i, ¬ Gate (a i) (evaluate (σ i) (w i)) (σ i (s i)) ∧
      ∀ j, j < i → Gate (a j) (evaluate (σ i) (w j)) (σ i (s j)))
    (good : ∀ i ∈ l, Q (evaluate (σ i) (w i)))
    (b : Fin n) (hs : ∀ i ∈ l, s i = b) : Mixed n l.length := by
  refine ⟨fun i => w (l.get i),fun i => σ (l.get i),fun i => ⟨good _ (l.get_mem i),?_⟩⟩
  intro j hj
  have he : l.get j < l.get i :=
    List.pairwise_iff_getElem.mp hl j.val i.val j.isLt i.isLt hj
  have hx := (hσ (l.get i)).2 (l.get j) he
  have off : σ (l.get i) (s (l.get i)) ≠ true :=
    fun ht => (hσ _).1 ⟨good _ (l.get_mem i),.inr ht⟩
  have hb := (hs _ (l.get_mem j)).trans (hs _ (l.get_mem i)).symm
  rw [hb] at hx
  refine ⟨hx.1,?_⟩
  intro hz
  have hp := hx.2.resolve_right off
  dsimp only at hz
  rw [hz] at hp
  exact (hσ _).1 ⟨good _ (l.get_mem j),.inl hp⟩

private theorem groups (w : Fin t → Eight (Fin n))
    (σ : Fin t → Fin n → Bool) (s : Fin t → Fin n)
    (F : Fin t → Word → Prop)
    (hσ : ∀ i, ¬ Gate (F i) (evaluate (σ i) (w i)) (σ i (s i)) ∧
      ∀ j, j < i → Gate (F j) (evaluate (σ i) (w j)) (σ i (s j)))
    (b : List (Fin n)) (l : List (Fin t)) (hl : l.Pairwise (fun x y => x < y))
    (good : ∀ i ∈ l, Q (evaluate (σ i) (w i)))
    (hs : ∀ i ∈ l, s i ∈ b) : ∃ k, Mixed n k ∧ l.length ≤ b.length*k := by
  induction b generalizing l with
  | nil =>
    cases l with
    | nil => exact ⟨0,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩, Nat.le_refl _⟩
    | cons a l => have hh := hs a (by simp); simp at hh
  | cons x b ih =>
    let p := fun i => decide (s i=x)
    let a := l.filter p
    let r := l.filter fun i => !(p i)
    have hg : Mixed n a.length := by
      apply group a (hl.sublist List.filter_sublist) w σ s F hσ
        (fun _ h => good _ (List.mem_filter.mp h).1) x
      intro i hi
      exact of_decide_eq_true (List.mem_filter.mp hi).2
    have hr : ∀ i ∈ r, s i ∈ b := by
      intro i hi
      obtain ⟨hm,hn⟩ := List.mem_filter.mp hi
      have ne : s i ≠ x := by simpa [p] using hn
      exact (List.mem_cons.mp (hs _ hm)).resolve_left ne
    obtain ⟨k,hk,he⟩ := ih r (hl.sublist List.filter_sublist)
      (fun _ h => good _ (List.mem_filter.mp h).1) hr
    have hv : a.length + r.length = l.length := split_length p l
    rw [List.length_cons]
    rcases Nat.le_total a.length k with h | h
    · refine ⟨k,hk,?_⟩
      rw [Nat.succ_mul]
      omega
    · refine ⟨a.length,hg,?_⟩
      have hh := Nat.mul_le_mul_left b.length h
      rw [Nat.succ_mul]
      omega

/-- An ordered version of switch extraction. The target is now only
    required to be a relative rejection on the tests in the extracted
    group, and to pass all earlier tests of that same group. -/
theorem extract (h : MixedSwitch n t) :
    ∃ k, Mixed n k ∧ t ≤ n*k + n*(n+1)/2 := by
  obtain ⟨w,s,F,σ,hσ⟩ := nonzero h
  let test := fun i => decide (Q (evaluate (σ i) (w i)))
  let good := (List.finRange t).filter test
  let bad := (List.finRange t).filter fun i => !(test i)
  have ht : good.length + bad.length = t := by
    simpa only [List.length_finRange] using split_length test (List.finRange t)
  have hn : good.Pairwise (fun x y => x < y) := (sorted t).filter _
  have hb : bad.Nodup := (Ordered.indices t).sublist List.filter_sublist
  have hg : ∀ i ∈ good, Q (evaluate (σ i) (w i)) :=
    fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  have hd : ∀ i ∈ bad, ¬Q (evaluate (σ i) (w i)) := by
    intro i hi
    simpa only [test,Bool.not_eq_true',decide_eq_false_iff_not] using
      (List.mem_filter.mp hi).2
  have hb' := OrderedSwitch.bad_bound bad hb w σ (fun i => (hσ i).1) hd
    (fun i j e => ((hσ i).2.2 j e).1)
  obtain ⟨k,hk,he⟩ := groups w σ s F (fun i => (hσ i).2) (List.finRange n) good
    hn hg (fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at he
  exact ⟨k,hk,by omega⟩

theorem cube {U : Nat} (h : MixedSwitch n t)
    (bound : ∀ k, Mixed n k → k^3 ≤ U * n^4) :
    (t - n*(n+1)/2)^3 ≤ U * n^7 := by
  obtain ⟨k,hk,ht⟩ := extract h
  calc
    (t - n*(n+1)/2)^3 ≤ (n*k)^3 :=
      Nat.pow_le_pow_left (by omega) _
    _ = n^3 * k^3 := Nat.mul_pow _ _ _
    _ ≤ n^3 * (U * n^4) := Nat.mul_le_mul_left _ (bound k hk)
    _ = U * n^7 := by grind

theorem shifted (h : MixedSwitch n t) :
    (t - n*(n+1)/2)^3 ≤ 55^3 * n^7 :=
  cube h (fun _ => Mixed.upper)

theorem upper (h : MixedSwitch n t) : t^3 ≤ 56^3 * n^7 := by
  have h₀ : n*(n+1)/2 ≤ n^2 := by
    rw [Nat.pow_two, Nat.mul_succ]
    have hm : n ≤ n*n := by
      cases n with
      | zero => exact Nat.le_refl _
      | succ a => rw [Nat.mul_succ]; omega
    omega
  by_cases ht : t ≤ 56*n^2
  · have h₁ : n^6 ≤ n^7 := by
      by_cases hn : n = 0
      · simp [hn]
      · exact Nat.pow_le_pow_right (by omega) (by decide)
    calc
      t^3 ≤ (56*n^2)^3 := Nat.pow_le_pow_left ht _
      _ = 56^3*n^6 := by grind
      _ ≤ 56^3*n^7 := Nat.mul_le_mul_left _ h₁
  · apply Nat.le_of_mul_le_mul_left (c:=55^3) _ (by decide)
    calc
      55^3*t^3 = (55*t)^3 := (Nat.mul_pow _ _ _).symm
      _ ≤ (56*(t - n*(n+1)/2))^3 := Nat.pow_le_pow_left (by omega) _
      _ = 56^3 * (t - n*(n+1)/2)^3 := Nat.mul_pow _ _ _
      _ ≤ 56^3 * (55^3 * n^7) := Nat.mul_le_mul_left _ (shifted h)
      _ = 55^3 * (56^3 * n^7) := by grind

end MixedSwitch

theorem R_gate (z : Word) (b : Bool) : R z b ↔ Gate P z b := by
  cases b <;> simp [R,Gate,Q] <;> grind

theorem OrderedSwitch.mixed {n t : Nat} (h : OrderedSwitch n t) : MixedSwitch n t := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun i => (f i).1,fun i => (f i).2,fun _ => P,?_⟩
  intro i
  obtain ⟨σ,hx,hy⟩ := hf i
  exact ⟨σ,fun e => hx ((R_gate _ _).mpr e),fun j hj => (R_gate _ _).mp (hy j hj)⟩

theorem OrderedSwitch.no_log {n t : Nat} (h : OrderedSwitch n t) :
    t^3 ≤ 56^3*n^7 := h.mixed.upper

theorem Switched.no_log {n t : Nat} (h : Switched n t) :
    t^3 ≤ 56^3*n^7 := h.ordered.no_log

end P1

#print axioms P1.OrderedSwitch.bad_bound
#print axioms P1.MixedSwitch.extract
#print axioms P1.MixedSwitch.shifted
#print axioms P1.MixedSwitch.upper
#print axioms P1.OrderedSwitch.no_log
#print axioms P1.Switched.no_log
