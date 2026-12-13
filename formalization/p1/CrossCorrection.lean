import BlockCuts

/-!
# Extending forms through a block join

Given an active split x | y,z, we can put the new equation on every
column of a symmetric matrix while preserving both diagonal blocks.
We use just one extra condition: the entry (y,z) is zero. The diagonal
has already been cleared. This is a correction of the cross block,
not a claim that old witnesses satisfied the new equation.
-/

namespace Erasure

open Forest P1.Trace

variable {n : Nat} {W : (Fin n → Rat) → Prop}
         {u : Table (Fin n)} {p : Fin n → Bool}
         {x y z : Fin n}

def mask (p : Fin n → Bool) (f : Fin n → Rat) (a : Fin n) : Rat :=
  if p a then f a else 0

def Stable (u : Table (Fin n)) (W : (Fin n → Rat) → Prop) :=
  ∀ p, u.Flat p → ∀ f, W f → W (mask p f)

def adjoin (W : (Fin n → Rat) → Prop) (x y z : Fin n) (f : Fin n → Rat) :=
  W f ∧ f x + f y + f z = 0

theorem adjoin_closed (hw : Closed W) : Closed (adjoin W x y z) := by
  refine ⟨⟨hw.1,by simp [Rat.add_zero]⟩,?_⟩
  intro f g k hf hg
  refine ⟨hw.2 f g k hf.1 hg.1,?_⟩
  have := hf.2
  have := hg.2
  simp only [axpy]
  grind

theorem Stable.adjoin {v : Table (Fin n)} (hs : Stable u W) (h : u.Step v)
    {b : Block (Fin n)} (hb : b ∈ v.blocks)
    (hx : x ∈ b.full) (hy : y ∈ b.full) (hz : z ∈ b.full) :
    Stable v (Erasure.adjoin W x y z) := by
  intro p hp f hf
  refine ⟨hs p (h.flat hp) _ hf.1,?_⟩
  simp only [mask,hp b hb y hy x hx,hp b hb z hz x hx]
  cases p x <;> simp [hf.2,Rat.add_zero]

structure Channel (W : (Fin n → Rat) → Prop) (M : Ready.Mat n) : Prop where
  sym : ∀ a b, M (a,b) = M (b,a)
  diag : ∀ a, M (a,a) = 0
  col : ∀ a, W (fun x => M (x,a))

theorem channel_closed (hw : Closed W) : Closed (Channel W) := by
  constructor
  · exact ⟨fun _ _ => rfl,fun _ => rfl,fun _ => hw.1⟩
  · intro f g k hf hg
    refine ⟨?_,?_,fun x => hw.2 _ _ k (hf.col x) (hg.col x)⟩
    · intro a b
      simp only [axpy,hf.sym a b,hg.sym a b]
    · intro a
      simp only [axpy,hf.diag,hg.diag,Rat.mul_zero,Rat.add_zero]

private theorem seed (hw : Closed W) (hs : Stable u W) (hp : u.Flat p)
    (f : Fin n → Rat) (hf : W f) (r : Rat) :
    W (fun a => if p a then r*f a else 0) := by
  have he : (fun a => if p a then r*f a else 0) =
      axpy (fun _ => 0) (mask p f) r := by
    funext a
    cases ep : p a <;> simp [axpy,mask,ep,Rat.zero_add]
  rw [he]
  exact hw.2 _ _ _ hw.1 (hs _ hp f hf)

private def subtract (M : Ready.Mat n) (r g q e : Fin n → Rat) : Ready.Mat n :=
  fun (a,b) => M (a,b) - g b*r a - r b*g a - e b*q a - q b*e a

private theorem subtract_col (hw : Closed W) {M : Ready.Mat n} (hM : Channel W M)
    {r g q e} (hr : W r) (hg : W g) (hq : W q) (he : W e) (b : Fin n) :
    W (fun a => subtract M r g q e (a,b)) := by
  have hx := hw.2 _ _ (-q b)
    (hw.2 _ _ (-e b) (hw.2 _ _ (-r b) (hw.2 _ _ (-g b) (hM.col b) hr) hg) hq) he
  have ha : (fun a => subtract M r g q e (a,b)) =
      axpy (axpy (axpy (axpy (fun a => M (a,b)) r (-g b)) g (-r b)) q (-e b)) e (-q b) := by
    funext a
    simp only [subtract,axpy]
    grind
  exact ha ▸ hx

/-- All old within-side entries (in particular all diagonals) survive.
    We may have y = z. -/
theorem cross_correction (hw : Closed W) (hs : Stable u W) (hp : u.Flat p)
    (hx : p x = true) (hy : p y = false) (hz : p z = false)
    {f : Fin n → Rat} (hf : adjoin W x y z f) (hn : f x ≠ 0)
    {M : Ready.Mat n} (hM : Channel W M) (h₀ : M (y,z) = 0) :
    ∃ N, Channel (adjoin W x y z) N ∧
      ∀ a b, p a = p b → N (a,b) = M (a,b) := by
  let P : Fin n → Bool := fun a => !(p a)
  have hP : u.Flat P := fun b hb a ha c hc =>
    congrArg Bool.not (hp b hb a ha c hc)
  let e := fun a => if p a then (f x)⁻¹ * f a else 0
  let g := fun a => if P a then -(f x)⁻¹ * f a else 0
  have he : W e := seed hw hs hp f hf.1 _
  have hg : W g := seed hw hs hP f hf.1 _
  have es : e x + e y + e z = 1 := by
    simp [e,hx,hy,hz,Rat.inv_mul_cancel _ hn,Rat.add_zero]
  have gs : g x + g y + g z = 1 := by
    simp [g,P,hx,hy,hz,Rat.zero_add]
    have hsum := hf.2
    have hinv := Rat.inv_mul_cancel _ hn
    grind
  let w := fun a => M (a,x) + M (a,y) + M (a,z)
  have hw' : W w := by
    have h := hw.2 _ _ 1 (hw.2 _ _ 1 (hM.col x) (hM.col y)) (hM.col z)
    have heq : w = axpy (axpy (fun a => M (a,x)) (fun a => M (a,y)) 1)
        (fun a => M (a,z)) 1 := by funext a; simp [w,axpy,Rat.one_mul]
    exact heq ▸ h
  let r := mask p w
  let s := mask P w
  let d := r x + r y + r z
  have hd : s x + s y + s z = d := by
    have hz' := (hM.sym z y).trans h₀
    simp [s,d,r,w,P,mask,hx,hy,hz,hM.diag,h₀,hz',hM.sym y x,hM.sym z x,
      Rat.zero_add,Rat.add_zero]
  let q := axpy s g (-d)
  have hr : W r := hs _ hp w hw'
  have hq : W q := hw.2 _ _ (-d) (hs _ hP w hw') hg
  have qs : q x + q y + q z = 0 := by
    simp only [q,axpy]
    grind
  have ws (b : Fin n) : w b = r b + q b + d * g b := by
    have add : w b = r b + s b := by
      cases eb : p b <;> simp [r,s,P,mask,eb,Rat.zero_add,Rat.add_zero]
    unfold q axpy
    grind
  let N := subtract M r g q e
  have eq (a b) (hab : p a = p b) : N (a,b) = M (a,b) := by
    cases hb : p b <;>
      simp [N,subtract,q,r,s,e,g,axpy,P,mask,hab,hb,Rat.mul_zero,Rat.zero_mul,
        Rat.add_zero] <;> grind
  refine ⟨N,⟨?_,fun a => (eq a a rfl).trans (hM.diag _),?_⟩,eq⟩
  · intro a b
    simp only [N,subtract,hM.sym a b]
    grind
  intro b
  refine ⟨subtract_col hw hM hr hg hq he b,?_⟩
  have hsum : M (x,b) + M (y,b) + M (z,b) = r b + q b + d * g b := by
    rw [hM.sym x b,hM.sym y b,hM.sym z b]
    exact ws b
  have dr : r x + r y + r z = d := rfl
  simp only [N,subtract]
  grind

end Erasure

#print axioms Erasure.cross_correction
