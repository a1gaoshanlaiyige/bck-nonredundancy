import Preclear

/-!
# Anchored cross pairs

If a triple joins two parts, its contribution to the bound is a
rectangle of strictly non-anchor coordinates. When it joins three
parts we use the pair between the two opposite anchors for free:
on a symmetric zero-diagonal form the triple equation kills that
entry. All paid entries remain available to later indices.
-/

namespace Erasure.Anchor
open Forest P1.Trace

variable {n : Nat} {W : (Fin n → Rat) → Prop} {M : Ready.Mat n}
         {a b c : Block (Fin n)} {x y z : Fin n} {r s : List (Fin n)}

def width (v : Nat) := (v-1)/2

def bin (v : Nat) := v*(v-1)/2

def price (v : Nat) := bin (width v)

theorem bin_mono {a b : Nat} (h : a ≤ b) : bin a ≤ bin b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h _))

theorem bin_add (a b : Nat) : bin (a+b) = bin a + bin b + a*b := by
  have parity (k : Nat) : 2 * bin k + k = k*k := by
    have he : 2 ∣ k*(k-1) := by
      rcases (show k = 2*(k/2) ∨ k-1 = 2*(k/2) by omega) with he|he
      · exact ⟨k/2*(k-1),by rw [← Nat.mul_assoc,← he]⟩
      · exact ⟨k/2*k,by rw [← Nat.mul_assoc,← he,Nat.mul_comm]⟩
    unfold bin
    rw [Nat.mul_div_cancel' he,Nat.mul_sub,Nat.mul_one]
    have hk : k ≤ k*k := by
      by_cases h : k = 0
      · simp [h]
      exact Nat.le_mul_of_pos_right k (by omega)
    omega
  have := parity a
  have := parity b
  have := parity (a+b)
  grind

theorem width_add (a b : Nat) : width a + width b ≤ width (a+b) := by
  unfold width
  omega

theorem price_add (a b : Nat) : price a + price b + width a * width b ≤ price (a+b) := by
  unfold price
  rw [← bin_add]
  exact bin_mono (width_add a b)

def box (l r : List (Fin n)) := l.flatMap fun a => r.map (fun b => (a,b))

theorem box_size (l r : List (Fin n)) : (box l r).length = l.length*r.length := by
  induction l with
  | nil => simp [box]
  | cons a l ih =>
    rw [box,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
    unfold box at ih
    omega

def ZeroOn (M : Ready.Mat n) (l : List (Fin n × Fin n)) :=
  ∀ a ∈ l, M a = 0

theorem zero_cat {l k} (h : ZeroOn M (l++k)) : ZeroOn M l ∧ ZeroOn M k :=
  ⟨fun _ ha => h _ ((List.subset_append_left _ _) ha),
    fun _ ha => h _ ((List.subset_append_right _ _) ha)⟩

def Rect (M : Ready.Mat n) (l r : List (Fin n)) :=
  ∀ a ∈ l, ∀ b ∈ r, M (a,b) = 0

theorem zero_box (h : ZeroOn M (box r s)) : Rect M r s :=
  fun a ha b hb => h _ (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩)

theorem Rect.flip (h : Rect M r s) (hm : Channel W M) : Rect M s r :=
  fun a ha b hb => (hm.sym a b).trans (h b hb a ha)

theorem combine_rect (h : Rect M r r) (k : Rect M s s) (t : Rect M r s)
    (hm : Channel W M) : Rect M (r++s) (r++s) := by
  intro a ha b hb
  rcases List.mem_append.mp ha with ha|ha <;> rcases List.mem_append.mp hb with hb|hb
  · exact h a ha b hb
  · exact t a ha b hb
  · exact t.flip hm a ha b hb
  exact k a ha b hb

structure Good (W : (Fin n → Rat) → Prop) (b : Block (Fin n)) : Prop where
  law : b.Good W
  sub : b.free ⊆ b.full

structure Arm (W : (Fin n → Rat) → Prop) (l : List (Fin n))
    (x : Fin n) (r : List (Fin n)) : Prop where
  sub : r ⊆ l
  seen : ∀ f, W f → Zero l f → f x = 0
  solve : ∀ f, W f → f x = 0 → Zero r f → Zero l f

/-- An anchor can even lie outside the block, as long as it is
    determined linearly by the block and has a nonzero value somewhere. -/
theorem arm (hw : Closed W) (h : Good W a)
    (known : ∀ f, W f → Zero a.full f → f x = 0)
    (live : ∃ f, W f ∧ f x ≠ 0) :
    ∃ r, Arm W a.full x r ∧ r.length ≤ width a.mass := by
  let unit : Block (Fin n) := ⟨[x],[x]⟩
  let link : Link W a unit :=
    ⟨fun f => f x,fun _ _ _ => rfl,known,fun _ _ hz => hz _ (by simp [unit]),live⟩
  obtain ⟨p,hp,hz⟩ := pivot hw h.law.solve (fun _ _ z => z) link
  refine ⟨a.free.erase p,⟨List.erase_subset.trans h.sub,known,?_⟩,?_⟩
  · intro f hf he hzero
    exact hz f hf hzero (by simpa [Forest.Zero,unit] using he)
  rw [List.length_erase_of_mem hp]
  have := h.law.cap
  unfold width
  omega

theorem arm_at (hw : Closed W) (h : Good W a) (hx : x ∈ a.full)
    (live : ∃ f, W f ∧ f x ≠ 0) :
    ∃ r, Arm W a.full x r ∧ r.length ≤ width a.mass :=
  arm hw h (fun _ _ hz => hz _ hx) live

variable {l k : List (Fin n)}

theorem Arm.extend (h : Arm W l x r) (hm : Channel W M)
    (hx : ∀ b ∈ k, M (x,b) = 0) (hz : Rect M r k) : Rect M l k :=
  fun a ha b hb => h.solve _ (hm.col b) (hx b hb) (fun c hc => hz c hc b hb) a ha

theorem Arm.seen_entries (h : Arm W l x r) (hm : Channel W M)
    (hz : Rect M l l) : ∀ b ∈ l, M (x,b) = 0 :=
  fun b hb => h.seen _ (hm.col b) (fun c hc => hz c hc b hb)

/-- Glue across the common anchor x using just the rectangle r by s. -/
theorem join_zero (h₁ : Arm W l x r) (h₂ : Arm W k x s)
    (hm : Channel W M) (hl : Rect M l l) (hk : Rect M k k)
    (h : ZeroOn M (box r s)) : Rect M (l++k) (l++k) := by
  have hx := h₁.seen_entries hm hl
  have hy := h₂.seen_entries hm hk
  have h' := h₁.extend hm (fun a (ha : a ∈ s) => hy a (h₂.sub ha)) (zero_box h)
  exact combine_rect hl hk ((h₂.extend hm hx (h'.flip hm)).flip hm) hm

theorem join_good (h₁ : Arm W l x r) (h₂ : Arm W k x s) (hx : x ∈ l)
    (hlen : r.length+s.length ≤ width (l.length+k.length)) :
    Good W ⟨l++k,x::(r++s)⟩ := by
  constructor
  · constructor
    · change 0 < (l++k).length
      have := List.length_pos_of_mem hx
      simp only [List.length_append]
      omega
    · change 2*(x::(r++s)).length ≤ (l++k).length+1
      simp only [List.length_cons,List.length_append]
      have := List.length_pos_of_mem hx
      unfold width at hlen
      omega
    intro f hf hz
    have hz' : Forest.Zero (r++s) f := fun _ h => hz _ (List.mem_cons_of_mem _ h)
    have he : f x = 0 := hz _ List.mem_cons_self
    obtain ⟨hr,hs⟩ := zero_append.mp hz'
    exact zero_append.mpr ⟨h₁.solve f hf he hr,h₂.solve f hf he hs⟩
  intro a ha
  rcases List.mem_cons.mp ha with he|he
  · subst a; exact (List.subset_append_left _ _) hx
  exact List.mem_append.mpr ((List.mem_append.mp he).imp (fun h => h₁.sub h) (fun h => h₂.sub h))

/-- The missing corner y,z of a rectangle is a consequence of the
    diagonal entries and the line through x,y,z. -/
theorem corner (hm : Channel W M) (e : Line W x y z) : M (y,z) = 0 := by
  have hx : M (x,x)+M (y,x)+M (z,x) = 0 := e.sum _ (hm.col x)
  have hy : M (x,y)+M (y,y)+M (z,y) = 0 := e.sum _ (hm.col y)
  have hz : M (x,z)+M (y,z)+M (z,z) = 0 := e.sum _ (hm.col z)
  rw [hm.diag,hm.sym y x,hm.sym z x] at hx
  rw [hm.diag,hm.sym z y] at hy
  rw [hm.diag] at hz
  grind

def cornerBox (y z : Fin n) (r s : List (Fin n)) :=
  (s.map fun b => (y,b)) ++ box r (z::s)

theorem corner_size (y z : Fin n) (r s : List (Fin n)) :
    (cornerBox y z r s).length = r.length*s.length+r.length+s.length := by
  simp only [cornerBox,List.length_append,List.length_map,box_size,List.length_cons]
  grind

theorem corner_zero (h₁ : Arm W l y r) (h₂ : Arm W k z s)
    (hm : Channel W M) (e : Line W x y z)
    (hl : Rect M l l) (hk : Rect M k k)
    (h : ZeroOn M (cornerBox y z r s)) : Rect M (l++k) (l++k) := by
  obtain ⟨hy,hb⟩ := zero_cat h
  have h' : ∀ a ∈ z::s, M (y,a) = 0 := by
    intro a ha
    rcases List.mem_cons.mp ha with he|he
    · subst a; exact corner hm e
    exact hy _ (List.mem_map.mpr ⟨a,he,rfl⟩)
  have hh := (h₁.extend hm h' (zero_box hb)).flip hm
  have hrect := h₂.extend hm (hh z List.mem_cons_self)
    (fun _ ha => hh _ (List.mem_cons_of_mem _ ha))
  exact combine_rect hl hk (hrect.flip hm) hm

theorem pair_arm (h₁ : Arm W l y r) (h₂ : Arm W k z s)
    (e : Line W x y z) (hy : y ∈ l) :
    Arm W (l++k) x (y::(r++s)) := by
  refine ⟨List.cons_subset.mpr ⟨(List.subset_append_left _ _) hy,?_⟩,?_,?_⟩
  · intro a ha
    exact List.mem_append.mpr ((List.mem_append.mp ha).imp (fun h => h₁.sub h) (fun h => h₂.sub h))
  · intro f hf h
    obtain ⟨hl,hk⟩ := zero_append.mp h
    have hh := e.sum f hf
    rw [h₁.seen f hf hl,h₂.seen f hf hk,Rat.add_zero,Rat.add_zero] at hh
    exact hh
  intro f hf hx h
  have h' : Forest.Zero (r++s) f := fun _ ha => h _ (List.mem_cons_of_mem _ ha)
  obtain ⟨hr,hs⟩ := zero_append.mp h'
  have hy' : f y = 0 := h _ List.mem_cons_self
  have hz := e.sum f hf
  rw [hx,hy',Rat.zero_add,Rat.zero_add] at hz
  exact zero_append.mpr ⟨h₁.solve f hf hy' hr,h₂.solve f hf hz hs⟩

end Erasure.Anchor

#print axioms Erasure.Anchor.join_zero
#print axioms Erasure.Anchor.corner_zero
#print axioms Erasure.Anchor.pair_arm
