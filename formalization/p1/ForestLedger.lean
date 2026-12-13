import DynamicTrace

/-!
# Small-to-large elimination with a permanent set of quadratic coordinates

A block has a list of labels and a shorter list of determining labels.
The span is specified by its zero test; we do not assume independent
determining labels. When a new relation joins two or three blocks we
can omit one determining label of a smallest block. Pairs once present
and then lost are stored permanently. Their cost is amortized by the
sum of v floor(log₂ v) over blocks.
-/

namespace Erasure.Forest
open P1.Trace

variable {A : Type} {W V : (A → Rat) → Prop}

structure Block (A : Type) where
  full : List A
  free : List A

def Zero (s : List A) (f : A → Rat) : Prop := ∀ x ∈ s, f x = 0

theorem zero_append {a b : List A} {f : A → Rat} :
    Zero (a ++ b) f ↔ Zero a f ∧ Zero b f := by
  simp only [Zero,List.mem_append]
  grind

namespace Block

variable {b c : Block A}

def mass (b : Block A) := b.full.length

def paid (b : Block A) := b.mass * b.mass.log2

def determines (W : (A → Rat) → Prop) (b : Block A) :=
  ∀ f, W f → Zero b.free f → Zero b.full f

structure Good (W : (A → Rat) → Prop) (b : Block A) : Prop where
  pos : 0 < b.mass
  cap : 2*b.free.length ≤ b.mass+1
  solve : determines W b

theorem Good.narrow (h : Good W b) (r : ∀ f, V f → W f) : Good V b :=
  ⟨h.pos,h.cap,fun f hf => h.solve f (r _ hf)⟩

def join (b c : Block A) : Block A := ⟨b.full ++ c.full,b.free ++ c.free⟩

theorem mass_join (b c : Block A) : (join b c).mass = b.mass+c.mass :=
  List.length_append

theorem determines_join (hb : determines W b) (hc : determines W c) :
    determines W (join b c) := by
  intro f hf hz
  obtain ⟨h₁,h₂⟩ := zero_append.mp hz
  exact zero_append.mpr ⟨hb f hf h₁,hc f hf h₂⟩

end Block

/-- A functional that vanishes if either block vanishes on its full
    label list. To pay for a merge it must be nonzero somewhere. -/
structure Link (W : (A → Rat) → Prop) (b c : Block A) where
  test : (A → Rat) → Rat
  add : ∀ f g r, test (axpy f g r) = test f + r * test g
  left : ∀ f, W f → Zero b.full f → test f = 0
  right : ∀ f, W f → Zero c.full f → test f = 0
  live : ∃ f, W f ∧ test f ≠ 0

variable {b c : Block A}

/-- If every individual free label could still vary with all others
    and the other block set to zero, clear that whole block without
    changing the value of the connecting functional: impossible. -/
theorem pivot [DecidableEq A] (hw : Closed W) (hb : b.determines W)
    (hc : c.determines W) (e : Link W b c) :
    ∃ p ∈ b.free, ∀ f, W f → Zero (b.free.erase p) f → Zero c.free f → Zero b.full f := by
  apply Classical.byContradiction
  intro h
  have active (p : A) (hp : p ∈ b.free) :
      ∃ f, W f ∧ e.test f = 0 ∧ f p ≠ 0 ∧ ∀ x ∈ b.free, x ≠ p → f x = 0 := by
    apply Classical.byContradiction
    intro hd
    apply h
    refine ⟨p,hp,?_⟩
    intro f hf hz hy
    apply hb f hf
    have hh : ∀ x ∈ b.free, x ≠ p → f x = 0 :=
      fun x hx hn => hz x ((List.mem_erase_of_ne hn).mpr hx)
    intro x hx
    by_cases hx' : x=p
    · subst x
      exact Classical.byContradiction fun he =>
        hd ⟨f,hf,e.right f hf (hc f hf hy),he,hh⟩
    exact hh x hx hx'
  have step (l : List A) (hl : l ⊆ b.free) :
      ∃ f, W f ∧ e.test f ≠ 0 ∧ Zero l f := by
    induction l with
    | nil =>
      obtain ⟨f,hf,hn⟩ := e.live
      exact ⟨f,hf,hn,by simp [Zero]⟩
    | cons p l ih =>
      obtain ⟨f,hf,hn,hz⟩ := ih (fun _ hx => hl (List.mem_cons_of_mem _ hx))
      by_cases he : f p = 0
      · exact ⟨f,hf,hn,fun x hx => (List.mem_cons.mp hx).elim
          (fun eq => eq ▸ he) (hz x)⟩
      obtain ⟨g,hg,ht,hp,hg'⟩ := active p (hl (by simp))
      refine ⟨axpy f g (-(f p / g p)),hw.2 _ _ _ hf hg,?_,?_⟩
      · rw [e.add,ht,Rat.mul_zero,Rat.add_zero]; exact hn
      intro x hx
      by_cases hx' : x = p
      · subst x
        unfold axpy
        rw [Rat.neg_mul,Rat.div_mul_cancel hp,Rat.add_neg_cancel]
      · simp only [axpy,hg' x (hl hx) hx',Rat.mul_zero,Rat.add_zero]
        exact hz _ ((List.mem_cons.mp hx).resolve_left hx')
  obtain ⟨f,hf,hn,hz⟩ := step b.free (fun _ a => a)
  exact hn (e.left f hf (hb f hf hz))

def mass : List (Block A) → Nat
  | [] => 0
  | b::r => b.mass + mass r

def bank : List (Block A) → Nat
  | [] => 0
  | b::r => b.paid + bank r

def pack : List (Block A) → Block A
  | [] => ⟨[],[]⟩
  | b::r => b.join (pack r)

theorem mass_perm {r s : List (Block A)} (h : r.Perm s) : mass r = mass s := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [mass,ih]
  | swap => simp only [mass]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem bank_perm {r s : List (Block A)} (h : r.Perm s) : bank r = bank s := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [bank,ih]
  | swap => simp only [bank]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem mass_append (r s : List (Block A)) : mass (r++s) = mass r + mass s := by
  induction r with
  | nil => simp [mass]
  | cons a l ih => simp only [List.cons_append,mass,ih,Nat.add_assoc]

theorem bank_append (r s : List (Block A)) : bank (r++s) = bank r + bank s := by
  induction r with
  | nil => simp [bank]
  | cons a l ih => simp only [List.cons_append,bank,ih,Nat.add_assoc]

theorem mass_pack (r : List (Block A)) : (pack r).mass = mass r := by
  induction r with
  | nil => rfl
  | cons b l ih => rw [pack,Block.mass_join,ih,mass]

theorem pack_cap {r : List (Block A)} (h : ∀ b ∈ r, b.Good W) :
    2*(pack r).free.length ≤ mass r + r.length ∧ (pack r).determines W := by
  induction r with
  | nil => exact ⟨Nat.le_refl 0,fun _ _ _ => by simp [Zero,pack]⟩
  | cons b l ih =>
    obtain ⟨hi,hs⟩ := ih (fun _ h' => h _ (List.mem_cons_of_mem _ h'))
    have hb := h b (by simp)
    refine ⟨?_,Block.determines_join hb.solve hs⟩
    simp only [pack,Block.join,List.length_append,mass,List.length_cons]
    have := hb.cap
    omega

theorem pack_mem {r : List (Block A)} (h : b ∈ r) :
    b.full ⊆ (pack r).full ∧ b.free ⊆ (pack r).free := by
  induction r with
  | nil => simp at h
  | cons x l ih =>
    rcases List.mem_cons.mp h with he | he
    · subst x; exact ⟨List.subset_append_left _ _,List.subset_append_left _ _⟩
    · exact ⟨(ih he).1.trans (List.subset_append_right _ _),
        (ih he).2.trans (List.subset_append_right _ _)⟩

private theorem lg_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases ha : a = 0
  · subst a; exact Nat.zero_le _
  · have hb : b ≠ 0 := by omega
    apply Classical.byContradiction
    intro g
    have := (Nat.log2_lt hb).mp (show b.log2 < a.log2 by omega)
    have := Nat.log2_self_le ha
    omega

private theorem lg_step {a b : Nat} (hp : 0 < a) (h : a ≤ b) :
    a.log2 + 1 ≤ (a+b).log2 := by
  have hb : a + b ≠ 0 := by omega
  apply Classical.byContradiction
  intro g
  have hi := (Nat.log2_lt hb).mp (show (a+b).log2 < a.log2 + 1 by omega)
  rw [Nat.pow_succ] at hi
  have := Nat.log2_self_le (by omega : a ≠ 0)
  omega

theorem bank_price (r : List (Block A)) (N : Nat) (h : mass r ≤ N) :
    bank r ≤ mass r * N.log2 := by
  induction r with
  | nil => simp [bank,mass]
  | cons b l ih =>
    rw [mass] at h
    rw [bank,mass,Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (lg_mono (by omega))) (ih (by omega))

structure Table (A : Type) where
  blocks : List (Block A)
  saved : List (A × A)

namespace Table

def ticket (u : Table A) (x y : A) : Prop :=
  (x,y) ∈ u.saved ∨ (y,x) ∈ u.saved ∨ ∃ d ∈ u.blocks, x ∈ d.free ∧ y ∈ d.free

structure Valid (u : Table A) (n : Nat) (W : (A → Rat) → Prop) : Prop where
  size : mass u.blocks = n
  price : u.saved.length ≤ bank u.blocks
  cover : ∀ x, ∃ d ∈ u.blocks, x ∈ d.full
  law : ∀ d ∈ u.blocks, d.Good W

structure Step (u v : Table A) : Prop where
  grow : ∀ d ∈ u.blocks, ∃ e ∈ v.blocks, d.full ⊆ e.full
  keep : ∀ x y, u.ticket x y → v.ticket x y

variable {u v w : Table A} {n : Nat}

theorem Step.refl (u : Table A) : u.Step u :=
  ⟨fun d hd => ⟨d,hd,fun _ h => h⟩,fun _ _ h => h⟩

theorem Step.trans (h : u.Step v) (g : v.Step w) : u.Step w := by
  refine ⟨?_,fun x y h' => g.keep x y (h.keep x y h')⟩
  intro d hd
  obtain ⟨e,he,h₁⟩ := h.grow d hd
  obtain ⟨f,hf,h₂⟩ := g.grow e he
  exact ⟨f,hf,h₁.trans h₂⟩

theorem Valid.narrow (hu : u.Valid n W) (h : ∀ f, V f → W f) : u.Valid n V :=
  ⟨hu.size,hu.price,hu.cover,fun d hd => (hu.law d hd).narrow h⟩

/-- Combine b with one or two other blocks. Only previously active
    pairs incident to p in b need to be saved. -/
theorem merge [DecidableEq A] (hw : Closed W) (hu : u.Valid n W)
    (b : Block A) (r l : List (Block A)) (hs : u.blocks.Perm (b :: (r++l)))
    (hr : r.length ≤ 2) (hm : b.mass ≤ mass r) (link : Link W b (pack r)) :
    ∃ v, v.Valid n W ∧ u.Step v ∧
      ∃ d ∈ v.blocks, ∀ e ∈ b::r, e.full ⊆ d.full := by
  have hf : ∀ e ∈ b::(r++l), e.Good W :=
    fun _ h => hu.law _ (hs.mem_iff.mpr h)
  have hb := hf b (by simp)
  obtain ⟨hc,hd⟩ := pack_cap (r:=r) (W:=W) (fun e he => hf e (by simp [he]))
  obtain ⟨p,hp,hz⟩ := pivot hw hb.solve hd link
  let d : Block A := ⟨b.full ++ (pack r).full,b.free.erase p ++ (pack r).free⟩
  let v : Table A := ⟨d::l,(b.free.map fun y => (p,y)) ++ u.saved⟩
  have md : d.mass = b.mass + mass r := by
    change (b.join (pack r)).mass = _
    rw [Block.mass_join,mass_pack]
  have gd : d.Good W := by
    have pos := hb.pos
    constructor
    · omega
    · rw [md]
      simp only [d,List.length_append,List.length_erase_of_mem hp]
      have := hb.cap
      have := List.length_pos_of_mem hp
      omega
    · intro f hwf ha
      obtain ⟨h₁,h₂⟩ := zero_append.mp ha
      exact zero_append.mpr ⟨hz f hwf h₁ h₂,hd f hwf h₂⟩
  have sub : ∀ e ∈ b::r, e.full ⊆ d.full := by
    intro e he
    rcases List.mem_cons.mp he with h | h
    · subst e; exact List.subset_append_left _ _
    · exact (pack_mem h).1.trans (List.subset_append_right _ _)
  have hi : d ∈ v.blocks := List.mem_cons_self
  have grow : ∀ e ∈ u.blocks, ∃ g ∈ v.blocks, e.full ⊆ g.full := by
    intro e he
    have he' := hs.mem_iff.mp he
    rcases List.mem_cons.mp he' with h | h
    · exact ⟨d,hi,sub e (by simp [h])⟩
    rcases List.mem_append.mp h with h | h
    · exact ⟨d,hi,sub e (List.mem_cons_of_mem _ h)⟩
    exact ⟨e,List.mem_cons_of_mem _ h,fun _ a => a⟩
  refine ⟨v,?_,⟨grow,?_⟩,d,hi,sub⟩
  · constructor
    · rw [← hu.size,mass_perm hs,mass,mass,mass_append]
      change d.mass + mass l = _
      omega
    · have h := hu.price
      rw [bank_perm hs,bank,bank_append] at h
      have bound : b.free.length ≤ b.mass := by
        have := hb.cap
        have := hb.pos
        omega
      have bd := Nat.mul_le_mul_left b.mass (lg_step hb.pos hm)
      rw [Nat.mul_add,Nat.mul_one] at bd
      have br := bank_price r (b.mass + mass r) (by omega)
      change (_ ++ u.saved : List (A × A)).length ≤ d.paid + bank l
      rw [List.length_append,List.length_map,Block.paid,md,Nat.add_mul]
      unfold Block.paid at h
      omega
    · intro x
      obtain ⟨e,he,hx⟩ := hu.cover x
      obtain ⟨g,hg,he'⟩ := grow e he
      exact ⟨g,hg,he' hx⟩
    · intro e he
      rcases List.mem_cons.mp he with h | h
      · exact h ▸ gd
      exact hf e (by simp [h])
  · intro x y ht
    rcases ht with h | h | ⟨e,he,hx,hy⟩
    · exact Or.inl ((List.subset_append_right _ _) h)
    · exact Or.inr (Or.inl ((List.subset_append_right _ _) h))
    rcases List.mem_cons.mp (hs.mem_iff.mp he) with h | h
    · subst e
      by_cases ax : x = p
      · subst x
        exact Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨y,hy,rfl⟩)))
      by_cases ay : y = p
      · subst y
        exact Or.inr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨x,hx,rfl⟩))))
      exact Or.inr (Or.inr ⟨d,hi,
        (List.subset_append_left _ _) ((List.mem_erase_of_ne ax).mpr hx),
        (List.subset_append_left _ _) ((List.mem_erase_of_ne ay).mpr hy)⟩)
    rcases List.mem_append.mp h with hr | hl
    · exact Or.inr (Or.inr ⟨d,hi,(List.subset_append_right _ _) ((pack_mem hr).2 hx),
        (List.subset_append_right _ _) ((pack_mem hr).2 hy)⟩)
    exact Or.inr (Or.inr ⟨e,List.mem_cons_of_mem _ hl,hx,hy⟩)

/-- One free singleton for every variable. -/
def start (n : Nat) : Table (Fin n) :=
  ⟨(List.finRange n).map (fun x => ⟨[x],[x]⟩),[]⟩

theorem start_valid {W : (Fin n → Rat) → Prop} : (start n).Valid n W := by
  constructor
  · have eq (l : List (Fin n)) : mass (l.map (fun x => ⟨[x],[x]⟩)) = l.length := by
      induction l with
      | nil => rfl
      | cons x l ih => simp [mass,Block.mass,ih,Nat.add_comm]
    rw [start]
    exact (eq _).trans List.length_finRange
  · exact Nat.zero_le _
  · intro x
    exact ⟨⟨[x],[x]⟩,List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩,by simp⟩
  · intro b hb
    obtain ⟨x,_,h⟩ := List.mem_map.mp hb
    subst b
    exact ⟨Nat.zero_lt_one,Nat.le_refl 2,fun _ _ hz => hz⟩

private def pairs : List A → List (A × A)
  | [] => []
  | x::l => ((x::l).map fun y => (x,y)) ++ pairs l

private theorem pairs_length (r : List A) :
    2*(pairs r).length = r.length * (r.length + 1) := by
  induction r with
  | nil => rfl
  | cons x l ih =>
    rw [pairs,List.length_append,List.length_map,List.length_cons,Nat.mul_add,ih]
    rw [Nat.mul_succ (l.length+1),Nat.succ_mul l.length (l.length+1)]
    omega

private theorem pairs_mem {x y : A} {l : List A} (hx : x ∈ l) (hy : y ∈ l) :
    (x,y) ∈ pairs l ∨ (y,x) ∈ pairs l := by
  induction l with
  | nil => simp at hx
  | cons a r ih =>
    rw [pairs]
    rcases List.mem_cons.mp hx with ha | hr
    · subst x; exact Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,hy,rfl⟩)))
    rcases List.mem_cons.mp hy with ha | hs
    · subst y
      exact Or.inr (List.mem_append.mpr (Or.inl
        (List.mem_map.mpr ⟨_,List.mem_cons_of_mem _ hr,rfl⟩)))
    exact (ih hr hs).imp (fun h => List.mem_append.mpr (Or.inr h))
      (fun h => List.mem_append.mpr (Or.inr h))

private theorem terminal (l : List (Block A)) (h : ∀ b ∈ l, b.Good W) :
    8*(l.flatMap fun b => pairs b.free).length ≤ (mass l)^2 + 7*mass l := by
  induction l with
  | nil => simp [mass]
  | cons b l ih =>
    have h₀ := h b (by simp)
    have ht := ih (fun _ hb => h _ (List.mem_cons_of_mem _ hb))
    have h₁ : 8*(pairs b.free).length ≤ b.mass^2 + 7*b.mass := by
      have he := Nat.mul_le_mul h₀.cap (Nat.add_le_add_right h₀.cap 2)
      have hh := pairs_length b.free
      have hr : 4*(b.free.length*(b.free.length+1)) =
          (2*b.free.length)*(2*b.free.length+2) := by grind
      have hu : (b.mass+1)*(b.mass+1+2) ≤ b.mass^2 + 7*b.mass := by
        have hv := h₀.pos
        grind
      omega
    rw [List.flatMap_cons,List.length_append,mass,Nat.mul_add]
    have hx : b.mass^2 + mass l ^ 2 ≤ (b.mass + mass l)^2 := by
      simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]
      omega
    omega

def slots (u : Table A) := u.saved ++ u.blocks.flatMap (fun b => pairs b.free)

theorem slot_count (h : u.Valid n W) :
    8*u.slots.length ≤ n^2 + 8*n*n.log2 + 7*n := by
  have h₁ := terminal _ h.law
  have h₂ := bank_price u.blocks n (Nat.le_of_eq h.size)
  rw [h.size] at h₁ h₂
  have := h.price
  rw [slots,List.length_append,Nat.mul_assoc 8 n]
  omega

theorem slot_mem {x y : A} (h : u.ticket x y) :
    (x,y) ∈ u.slots ∨ (y,x) ∈ u.slots := by
  rcases h with h | h | ⟨b,hb,hx,hy⟩
  · exact Or.inl (List.mem_append.mpr (Or.inl h))
  · exact Or.inr (List.mem_append.mpr (Or.inl h))
  exact (pairs_mem hx hy).imp
    (fun h => List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨b,hb,h⟩)))
    (fun h => List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨b,hb,h⟩)))

end Table
end Erasure.Forest

#print axioms Erasure.Forest.pivot
#print axioms Erasure.Forest.Table.merge
#print axioms Erasure.Forest.Table.slot_count
