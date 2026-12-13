import CenteredSquares

/-!
# Sharp leading term for the ordinary two erasures

The two predicates, and the option to restore the omitted permutation,
can vary per test. Only one common pool of n Boolean variables is used;
there is no distinctness restriction inside or across tests.

After at most n exceptional tests, all earlier and current complete
line equations hold. At each remaining index we join the blocks for
three of these lines. All coordinates for the quadratic test then lie
in one block. Its free pairs at this instant suffice even for the
subsequent triangular elimination, since this elimination keeps the
equations through the current index. In particular we never apply a
future equation to an earlier witness.
-/

namespace Erasure
open Forest P1.Dynamic P1.Trace
open P1 (Eight)

variable {n t : Nat}

namespace Ready

variable (d : Ready n t)

def Clear (u : Table (Fin n)) (M : Mat n) := ∀ x y, u.ticket x y → M (x,y) = 0

private theorem cleared (i : Fin t) (M : Mat n) (hm : d.Form i M)
    {u : Table (Fin n)} (hu : u.Valid n (d.before i)) (hz : Clear u M)
    {b : Block (Fin n)} (hb : b ∈ u.blocks) :
    ∀ x ∈ b.full, ∀ y ∈ b.full, M (x,y) = 0 := by
  have solve := (hu.law b hb).solve
  intro x hx y hy
  apply solve _ (hm.col y) _ x hx
  intro a ha
  change M (a,y) = 0
  rw [hm.sym]
  apply solve _ (hm.col a) _ y hy
  intro w hw
  exact hz w a (Or.inr (Or.inr ⟨b,hb,hw,ha⟩))

/-- A single current index. Start with x. The first line adds a,s,
    the third b,w, and the second y,u. No connection using v is needed. -/
private theorem install (i : Fin t) {u : Table (Fin n)} (hu : u.Valid n (d.before i)) :
    ∃ v, v.Valid n (d.before i) ∧ u.Step v ∧
      ∀ M, d.Form i M → Clear v M → Test (d.clause i) M := by
  obtain ⟨x,a,s,b,y,r,w,z,hc⟩ :
      ∃ x a s b y r w z, d.clause i = (x,a,s,b,y,r,w,z) := by
    rcases d.clause i with ⟨x,a,s,b,y,r,w,z⟩
    exact ⟨_,_,_,_,_,_,_,_,rfl⟩
  have laws (f : Fin n → Rat) (h : d.before i f) :
      f x + f a + f s = 0 ∧ f b + f y + f r = 0 ∧
      f x + f b + f w = 0 ∧ f a + f y + f z = 0 := by
    have e := h i (Fin.le_refl _)
    rw [hc] at e
    exact e
  have live : d.before i (d.row i) := d.lines i
  have e₁ : Line (d.before i) x a s :=
    ⟨fun f hf => (laws f hf).1,_,live,d.live i _,d.live i _,d.live i _⟩
  have e₂ : Line (d.before i) x b w :=
    ⟨fun f hf => (laws f hf).2.2.1,_,live,d.live i _,d.live i _,d.live i _⟩
  have e₃ : Line (d.before i) b y r :=
    ⟨fun f hf => (laws f hf).2.1,_,live,d.live i _,d.live i _,d.live i _⟩
  obtain ⟨b₀,hb₀,hx⟩ := hu.cover x
  obtain ⟨u₁,h₁,g₁,b₁,hb₁,v₁,ha,hs⟩ := Table.connect (d.closed i) hu hb₀ hx e₁
  obtain ⟨u₂,h₂,g₂,b₂,hb₂,v₂,hb,_⟩ := Table.connect (d.closed i) h₁ hb₁ (v₁ hx) e₂
  obtain ⟨u₃,h₃,g₃,b₃,hb₃,v₃,_,hr⟩ := Table.connect (d.closed i) h₂ hb₂ hb e₃
  refine ⟨u₃,h₃,(g₁.trans g₂).trans g₃,?_⟩
  intro M hm hz
  have zero := d.cleared i M hm h₃ hz hb₃
  have sx := v₃ (v₂ (v₁ hx))
  have sa := v₃ (v₂ ha)
  have ss := v₃ (v₂ hs)
  rw [hc]
  simp only [Test,zero _ ss _ ss,zero _ ss _ hr,zero _ hr _ hr,zero _ sx _ sx,
    zero _ sa _ sa,Rat.add_zero,Rat.mul_zero]


private theorem process (l : List (Fin t)) (hl : l.Pairwise (fun x y => x < y))
    {W : (Fin n → Rat) → Prop} {u : Table (Fin n)} (hu : u.Valid n W)
    (hs : ∀ i ∈ l, ∀ f, d.before i f → W f) :
    ∃ v : Table (Fin n), 8*v.slots.length ≤ n^2+8*n*n.log2+7*n ∧ u.Step v ∧
      ∀ i ∈ l, ∀ M, d.Form i M → Clear v M → Test (d.clause i) M := by
  induction l generalizing W u with
  | nil => exact ⟨u,Table.slot_count hu,Table.Step.refl _,by simp⟩
  | cons i l ih =>
    obtain ⟨hlt,hl'⟩ := List.pairwise_cons.mp hl
    obtain ⟨v,hv,huv,hi⟩ := d.install i (hu.narrow (hs i (by simp)))
    obtain ⟨w,hw,hvw,hg⟩ := ih hl' hv (fun j hj _ hh =>
      d.narrow (show i ≤ j by have := hlt j hj; omega) hh)
    refine ⟨w,hw,huv.trans hvw,?_⟩
    intro j hj M hm hz
    rcases List.mem_cons.mp hj with he | he
    · subst j; exact hi M hm (fun x y e => hz x y (hvw.keep x y e))
    exact hg _ he _ hm hz

include d in
/-- Every surviving witness would have to be a symmetric matrix that
    vanishes on the retained entries while failing its own test. -/
theorem sharp : 8*t ≤ n^2+8*n*n.log2+7*n := by
  obtain ⟨u,hu,_,good⟩ := d.process (List.finRange t) (sorted t)
    (Table.start_valid (n:=n) (W:=fun _ => True)) (fun _ _ _ _ => trivial)
  obtain ⟨s,V,_,_,hl,hv,hz⟩ := clear_tri d.Pass d.Hit d.pass_closed d.stable
    (List.finRange t) (P1.Ordered.indices t) (fun i => squareRow (d.row i)) d.tri u.slots
  have empty : s = [] := by
    apply Classical.byContradiction
    intro he
    let i := s.get ⟨0,List.length_pos_iff.mpr he⟩
    have hi : i ∈ s := s.get_mem _
    obtain ⟨hm,hbad⟩ := (hv i hi).1
    apply hbad
    apply good i (List.mem_finRange _) (V i) hm
    intro x y hh
    rcases Table.slot_mem hh with ha | ha
    · exact hz i hi _ ha
    rw [hm.sym]
    exact hz i hi _ ha
  rw [empty,List.length_nil,List.length_finRange] at hl
  omega

end Ready

theorem Chain.sharp {m : Fin t → Mode} (h : Chain n t m) :
    8*t ≤ n^2+8*n*n.log2+15*n := by
  obtain ⟨k,hk,⟨d⟩⟩ := h.ready
  have := d.sharp
  omega

theorem Private.sharp {m : Fin t → Mode} (h : Private n t m) :
    8*t ≤ n^2+8*n*n.log2+15*n := h.chain.sharp

/-- A common family for every choice of modes, with the same leading
    coefficient. All labels (including the shared zero) count towards n. -/
def atBudget (n : Nat) : Nat :=
  let k := (n-1)/2
  k*(k-1)/2

private theorem matching_pos (hn : 0 < n) (m : Fin (atBudget n) → Mode) :
    Private n (atBudget n) m ∧ n^2 ≤ 8*(atBudget n)+6*n := by
  let k := (n-1)/2
  have hk : 2*k+1 ≤ n := by omega
  refine ⟨lower hk m,?_⟩
  change n^2 ≤ 8*(k*(k-1)/2)+6*n
  have hp := Nat.pow_le_pow_left (show n ≤ 2*k+2 by omega) 2
  have he : 2 ∣ k*(k-1) := by
    rcases (show k = 2*(k/2) ∨ k-1 = 2*(k/2) by omega) with he|he
    · exact ⟨k/2*(k-1),by rw [← Nat.mul_assoc,← he]⟩
    · exact ⟨k/2*k,by rw [← Nat.mul_assoc,← he,Nat.mul_comm]⟩
  have he' := Nat.mul_div_cancel' he
  have hq := Nat.mul_sub k k 1
  rw [Nat.mul_one] at hq
  have hh : (2*k+2)^2 = 4*(k*k)+8*k+4 := by grind
  omega


/-- The empty zero-budget family is included. -/
theorem matching (n : Nat) (m : Fin (atBudget n) → Mode) :
    Private n (atBudget n) m ∧ n^2 ≤ 8*(atBudget n)+6*n := by
  cases n with
  | zero =>
    exact ⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,by decide⟩
  | succ k => exact matching_pos (Nat.zero_lt_succ k) m

/-- Zero-based i,j,k specify the columns of the ones in the three rows.
    Keep columns 0,1 in the last row for P₁/Q₁, or 0,2 for P₂/Q₂. -/
def project (m : Mode) (i j k : Fin 3) : P1.Word :=
  (decide (i = 0),decide (i = 1),decide (i = 2),
   decide (j = 0),decide (j = 1),decide (j = 2),
   decide (k = 0),decide (k = if m.eraseZero then 2 else 1))

def permitted (m : Mode) (i j k : Fin 3) : Prop :=
  i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ (m.restore = true ∨ ¬(i = 0 ∧ j = 1 ∧ k = 2))

set_option synthInstance.maxSize 2048 in
local instance wordDec : DecidableEq P1.Word := inferInstance

theorem projected (m : Mode) (i j k : Fin 3) :
    accepts m (project m i j k) ↔ permitted m i j k := by
  rcases m with ⟨a,b⟩
  cases a <;> cases b <;> revert i j k <;>
    simp only [permitted,accepts,Bool.false_eq_true,if_true,if_false] <;> decide

theorem bridge (m : Mode) (z : P1.Word) :
    accepts m z ↔ ∃ i j k, permitted m i j k ∧ z = project m i j k := by
  constructor
  · rcases m with ⟨a,b⟩
    cases a <;> cases b <;> intro h <;>
      simp only [accepts,Bool.false_eq_true,if_true,if_false,P1.Q,P2.Q,P1.P,P2.P] at h <;>
      repeat' (first | (rcases h with h | h) | (subst z))
    all_goals unfold permitted; decide
  · rintro ⟨i,j,k,h,rfl⟩
    exact (projected _ _ _ _).mpr h

end Erasure

#print axioms Erasure.Ready.sharp
#print axioms Erasure.Chain.sharp
#print axioms Erasure.Private.sharp
#print axioms Erasure.matching
#print axioms Erasure.bridge
