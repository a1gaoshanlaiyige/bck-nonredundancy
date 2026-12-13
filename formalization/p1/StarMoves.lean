import PrivateStar

/-!
# Private tests on an affine Boolean slice

The assignments are indexed by the support of a chosen collection
of Boolean arms. Given a base row O and singleton rows S_i, every
other low row is O plus its selected singleton changes. A rejected
test accepted at O and at all singletons forbids a pair of arms.
For P1, a further accepted row Z can exclude even such a pair,
under two explicit compatibility conditions.
-/

namespace Erasure.Star

open Latin
open P1 (Word Eight evaluate)
variable {D : Type} {k : Nat}

def wt (I : List (Fin k)) (p : Fin k → Bool) : Nat :=
  (I.map fun i => (p i).toNat).sum

/-- Affine interpolation at a single Boolean coordinate, written without
    subtraction. The set I is ordinarily a list of distinct arm indices. -/
def Aff (I : List (Fin k)) (x : Bool) (p : Fin k → Bool) (b : Bool) : Prop :=
  x.toNat + wt I p = b.toNat + I.length*x.toNat

def Interp (I : List (Fin k)) (O : D → Bool) (S : Fin k → D → Bool) (r : D → Bool) :=
  ∀ x, Aff I (O x) (fun i => S i x) (r x)

variable {I : List (Fin k)} {o u v x y z : Bool} {p q s : Fin k → Bool}
  {O Z w : D → Bool} {S : Fin k → D → Bool}

theorem wt_line (I : List (Fin k)) (h : ∀ i, one (p i) (q i) (s i)) :
    wt I p + wt I q + wt I s = I.length := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    simp only [wt,List.map_cons,List.sum_cons,List.length_cons] at *
    have := h i
    unfold one at this
    omega

theorem Aff.one (hx : Aff I o p x) (hy : Aff I u q y) (hz : Aff I v s z)
    (ho : Latin.one o u v) (hs : ∀ i, Latin.one (p i) (q i) (s i)) :
    Latin.one x y z := by
  have := wt_line I hs
  unfold Latin.one at ho ⊢
  have he := congrArg (I.length * ·) ho
  simp only [Nat.mul_add,Nat.mul_one] at he
  unfold Aff at *
  omega

theorem Aff.third (hx : Aff I o p x) (hy : Aff I u q y)
    (ho : Latin.one o u v) (hs : ∀ i, Latin.one (p i) (q i) (s i))
    (hr : Latin.one x y z) : Aff I v s z := by
  have := wt_line I hs
  unfold Latin.one at ho hr
  have he := congrArg (I.length * ·) ho
  simp only [Nat.mul_add,Nat.mul_one] at he
  unfold Aff at *
  omega

theorem Aff.flip (h : Aff I o p x) : Aff I (!o) (fun i => !p i) (!x) := by
  have comp : wt I p + wt I (fun i => !p i) = I.length := by
    clear h
    induction I with
    | nil => rfl
    | cons i I ih =>
      simp only [wt,List.map_cons,List.sum_cons,List.length_cons] at *
      cases p i <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,
        Bool.toNat_false] <;> omega
  unfold Aff at *
  cases o <;> cases x <;>
    simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false,
      Nat.mul_zero,Nat.mul_one] at * <;> omega

theorem wt_ge {i : Fin k} (hi : i ∈ I) (hp : p i = true) : 1 ≤ wt I p := by
  induction I with
  | nil => simp at hi
  | cons j I ih =>
    rw [wt,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with e|h
    · subst j; simp [hp]
    have := ih h
    unfold wt at this
    omega

theorem wt_find (h : 1 ≤ wt I p) : ∃ i ∈ I, p i = true := by
  induction I with
  | nil => simp [wt] at h
  | cons j I ih =>
    cases he : p j
    · simp [wt,he] at h
      obtain ⟨i,hi,hp⟩ := ih h
      exact ⟨i,List.mem_cons_of_mem j hi,hp⟩
    · exact ⟨j,List.mem_cons_self,he⟩

theorem wt_two {i j : Fin k} (hi : i ∈ I) (hj : j ∈ I) (ne : i ≠ j)
    (hp : p i = true) (hq : p j = true) : 2 ≤ wt I p := by
  induction I with
  | nil => simp at hi
  | cons a I ih =>
    rw [wt,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hi with e|h
    · subst a
      have hb := wt_ge ((List.mem_cons.mp hj).resolve_left (Ne.symm ne)) hq
      unfold wt at hb
      simp only [hp,Bool.toNat_true]
      omega
    rcases List.mem_cons.mp hj with e|h'
    · subst a
      have hb := wt_ge h hp
      unfold wt at hb
      simp only [hq,Bool.toNat_true]
      omega
    have := ih h h'
    unfold wt at this
    omega

theorem Aff.rise (h : Aff I false p x) {i : Fin k} (hi : i ∈ I)
    (hp : p i = true) : x = true := by
  have := wt_ge hi hp
  cases x
  · simp [Aff] at h; omega
  rfl

theorem Aff.stay (h : Aff I true p true) {i : Fin k} (hi : i ∈ I) : p i = true := by
  cases hp : p i
  · have h' := h.flip
    have hn : (!p i) = true := by simp [hp]
    have hl := wt_ge (p := fun j => !p j) hi hn
    simp [Aff] at h'
    omega
  rfl

theorem Aff.new (h : Aff I false p true) : ∃ i ∈ I, p i = true := by
  apply wt_find
  simp [Aff] at h
  omega

theorem Aff.separate (h : Aff I o p x) {i j : Fin k} (hi : i ∈ I) (hj : j ∈ I)
    (hne : i ≠ j) : o = true → p i = false → p j = true := by
  intro hb hp
  subst o
  cases hq : p j
  · have h' := h.flip
    have ht := wt_two (p := fun a => !p a) hi hj hne (by simp [hp]) (by simp [hq])
    cases x <;> simp [Aff] at h' <;> omega
  rfl

set_option synthInstance.maxSize 2048 in
local instance : DecidableEq Word := inferInstance

def cols (c : Eight D) : List D :=
  let (x,a,s,b,y,u,w,v) := c
  [x,a,s,b,y,u,w,v]

private theorem table : ∀ x a s b y u w v : Bool, P1.Q (x,a,s,b,y,u,w,v) ↔
    one x a s ∧ one b y u ∧ one x b w ∧ one a y v ∧ ¬ (s = true ∧ u = true) := by
  unfold one
  decide

/-- A failed Q test that passes on O and every singleton has two
    mutually incompatible singleton moves. In particular its off-axis
    collision is detected on the support itself. -/
theorem locateQ {c : Eight D} (h : Interp I O S w)
    (h₀ : P1.Q (evaluate O c)) (hs : ∀ i, P1.Q (evaluate (S i) c))
    (hw : ¬ P1.Q (evaluate w c)) :
    ∃ x y : D, O x = false ∧ O y = false ∧ w x = true ∧ w y = true ∧
      (∀ σ, P1.Q (evaluate σ c) → ¬(σ x = true ∧ σ y = true)) ∧
      x ∈ cols c ∧ y ∈ cols c := by
  rcases c with ⟨a,b,x,d,e,y,f,g⟩
  simp only [evaluate,table] at h₀ hs hw
  have ha := (h a).one (h b) (h x) h₀.1 (fun i => (hs i).1)
  have hd := (h d).one (h e) (h y) h₀.2.1 (fun i => (hs i).2.1)
  have hf := (h a).one (h d) (h f) h₀.2.2.1 (fun i => (hs i).2.2.1)
  have hg := (h b).one (h e) (h g) h₀.2.2.2.1 (fun i => (hs i).2.2.2.1)
  have bad := Classical.byContradiction (p := w x = true ∧ w y = true)
    (fun hn => hw ⟨ha,hd,hf,hg,hn⟩)
  have fix (r s : D) (ho : ¬(O r = true ∧ O s = true))
      (hi : ∀ i, ¬(S i r = true ∧ S i s = true)) (hr : w r = true) (hk : w s = true) :
      O r = false := by
    cases he : O r
    · rfl
    have hz := Bool.eq_false_iff.mpr (fun e => ho ⟨he,e⟩)
    have h₁ := h r
    have h₂ := h s
    rw [hr,he] at h₁
    rw [hk,hz] at h₂
    obtain ⟨i,im,ht⟩ := h₂.new
    exact (hi i ⟨h₁.stay im,ht⟩).elim
  refine ⟨x,y,fix x y h₀.2.2.2.2 (fun i => (hs i).2.2.2.2) bad.1 bad.2,
    fix y x (fun hn => h₀.2.2.2.2 hn.symm) (fun i hn => (hs i).2.2.2.2 hn.symm) bad.2 bad.1,
    bad.1,bad.2,fun σ hσ => ?_,by simp [cols],by simp [cols]⟩
  exact ((table _ _ _ _ _ _ _ _).mp hσ).2.2.2.2

theorem cols_base (m : Mode) (c : Eight D) : cols (base m c) ⊆ cols c := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  unfold base
  split
  · intro i hi
    simp only [cols,P2.transpose23,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
    grind
  exact List.Subset.refl _

theorem cols_aux (c : Eight D) : cols (aux c) ⊆ cols c := by
  rcases c with ⟨x,a,s,b,y,u,w,v⟩
  intro i hi
  simp only [cols,aux,List.mem_cons,List.not_mem_nil,or_false] at hi ⊢
  grind

def RejectPair (m : Mode) (c : Eight D) (O : D → Bool) (S : Fin k → D → Bool)
    (i j : Fin k) : Prop :=
  ∃ x y : D, O x = false ∧ O y = false ∧ S i x = true ∧ S j y = true ∧
    x ∈ cols c ∧ y ∈ cols c ∧
    ∀ σ, accepts m (evaluate σ c) → ¬(σ x = true ∧ σ y = true)

theorem locate {c : Eight D} {m : Mode} (h : Interp I O S w)
    (h₀ : accepts m (evaluate O c)) (hs : ∀ i, accepts m (evaluate (S i) c))
    (hw : ¬ accepts m (evaluate w c)) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ RejectPair m c O S i j := by
  have alt : ∃ d : Eight D, cols d ⊆ cols c ∧ ¬ P1.Q (evaluate w d) ∧
      ∀ σ, accepts m (evaluate σ c) → P1.Q (evaluate σ d) := by
    by_cases hb : P1.Q (evaluate w (base m c))
    · have hm : m.restore ≠ true := fun e => hw ((reduce _ _ _).mpr ⟨hb,Or.inl e⟩)
      exact ⟨aux c,cols_aux c,fun e => hw ((reduce _ _ _).mpr ⟨hb,Or.inr e⟩),
        fun _ e => ((reduce _ _ _).mp e).2.resolve_left hm⟩
    exact ⟨base m c,cols_base m c,hb,fun _ e => ((reduce _ _ _).mp e).1⟩
  obtain ⟨d,sub,bad,ok⟩ := alt
  obtain ⟨x,y,hx,hy,hx',hy',ban,memx,memy⟩ :=
    locateQ h (ok _ h₀) (fun i => ok _ (hs i)) bad
  have xx := h x
  have yy := h y
  rw [hx,hx'] at xx
  rw [hy,hy'] at yy
  obtain ⟨i,hi,pi⟩ := xx.new
  obtain ⟨j,hj,qj⟩ := yy.new
  refine ⟨i,hi,j,hj,?_,x,y,hx,hy,pi,qj,sub memx,sub memy,fun σ e => ban _ (ok σ e)⟩
  intro e
  subst j
  exact ban _ (ok _ (hs i)) ⟨pi,qj⟩

theorem RejectPair.fire {m : Mode} {c : Eight D} {i j : Fin k}
    (p : RejectPair m c O S i j) (h : Interp I O S w)
    (hi : i ∈ I) (hj : j ∈ I) : ¬accepts m (evaluate w c) := by
  obtain ⟨x,y,hx,hy,p,q,_,_,ban⟩ := p
  have hx' := h x
  have hy' := h y
  rw [hx] at hx'
  rw [hy] at hy'
  exact fun e => ban _ e ⟨hx'.rise hi p,hy'.rise hj q⟩

end Erasure.Star

#print axioms Erasure.Star.locate
#print axioms Erasure.Star.RejectPair.fire
