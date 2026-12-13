import StarDense

/-!
# Turning a private family into isolated lines and square tickets

Repeated physical variables and equal witness columns are permitted.
Compress columns just for the analysis. The compressed witnesses
are still evaluations of the *original* table. A failed clause can
be replaced by one of two restored tests, even when different modes
occur on different rows.
-/

namespace Erasure.Star
open Latin P1.Spread
open P1 (Eight evaluate)
variable {n t : Nat} {m : Fin t → Mode} {T : Table n t m}
    {U G : List (Fin n)} {s : List (Fin t)} {i : Fin t}
    {x y a b z : Fin n}

def Separated (T : Table n t m) (U : List (Fin n)) :=
  ∀ x ∈ U, ∀ y ∈ U, (∀ i, T.w i x = T.w i y) → x = y

structure Reps (T : Table n t m) (U : List (Fin n)) : Prop where
  nd : U.Nodup
  sep : Separated T U
  cover : ∀ x, ∃ y ∈ U, ∀ i, T.w i x = T.w i y

theorem Table.reps (T : Table n t m) : ∃ U, Reps T U := by
  have thin (l : List (Fin n)) : ∃ r : List (Fin n), r.Nodup ∧ Separated T r ∧
      ∀ x ∈ l, ∃ y ∈ r, ∀ i, T.w i x = T.w i y := by
    induction l with
    | nil => exact ⟨[],by simp,by simp [Separated],by simp⟩
    | cons z l ih =>
      obtain ⟨r,nd,sep,cover⟩ := ih
      by_cases ex : ∃ y ∈ r, ∀ i, T.w i z = T.w i y
      · exact ⟨r,nd,sep,fun x hx => (List.mem_cons.mp hx).elim (fun e => e.symm ▸ ex)
          (cover x)⟩
      have fresh : z ∉ r := fun h => ex ⟨z,h,fun _ => rfl⟩
      refine ⟨z::r,List.nodup_cons.mpr ⟨fresh,nd⟩,?_,?_⟩
      · intro x hx y hy he
        rcases List.mem_cons.mp hx with rfl|h₁ <;>
          rcases List.mem_cons.mp hy with he'|h₂
        · exact he'.symm
        · exact False.elim (ex ⟨y,h₂,he⟩)
        · subst y
          exact False.elim (ex ⟨x,h₁,fun i => (he i).symm⟩)
        exact sep _ h₁ _ h₂ he
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact ⟨_,List.mem_cons_self,fun _ => rfl⟩
      obtain ⟨y,hy,he⟩ := cover x h
      exact ⟨y,List.mem_cons_of_mem _ hy,he⟩
  obtain ⟨U,nd,sep,cover⟩ := thin (List.finRange n)
  exact ⟨U,nd,sep,fun x => cover x (List.mem_finRange x)⟩

theorem Separated.third (h : Separated T U) (ha : a ∈ U) (hb : b ∈ U)
    (p : Triple T x y a) (q : Triple T x y b) : a = b := by
  apply h _ ha _ hb
  intro r
  have p' := p r
  have q' := q r
  unfold one at *
  have eq : (T.w r a).toNat = (T.w r b).toNat := by omega
  cases ha' : T.w r a <;> cases hb' : T.w r b <;> simp [ha',hb'] at eq ⊢

/-- A union of connected components of the true-triple system on U. -/
def Shut (T : Table n t m) (U G : List (Fin n)) :=
  ∀ x ∈ G, ∀ a ∈ U, ∀ b ∈ U, Triple T x a b → a ∈ G

def CutLink (T : Table n t m) (U : List (Fin n)) (x y : Fin n) :=
  ∀ G, Shut T U G → x ∈ G → y ∈ G

def LinearHit (T : Table n t m) (i : Fin t) (x a b : Fin n) :=
  ∀ j, one (T.w j x) (T.w j a) (T.w j b) ↔ j ≠ i

structure Grid (T : Table n t m) (U : List (Fin n)) (i : Fin t) where
  x : Fin n
  a : Fin n
  r : Fin n
  b : Fin n
  y : Fin n
  u : Fin n
  w : Fin n
  v : Fin n
  memX : x ∈ U
  memA : a ∈ U
  memR : r ∈ U
  memB : b ∈ U
  memY : y ∈ U
  memU : u ∈ U
  memW : w ∈ U
  memV : v ∈ U
  top : Triple T x a r
  bottom : Triple T b y u
  left : Triple T x b w
  right : Triple T a y v
  spot : Spot T i r u

set_option synthInstance.maxSize 2048 in
local instance : DecidableEq P1.Word := inferInstance

private theorem one_table : ∀ x a r b y u w v : Bool,
    P1.Q (x,a,r,b,y,u,w,v) ↔
      (one x a r ∧ one b y u ∧ one x b w ∧ one a y v) ∧ ¬ (r = true ∧ u = true) := by
  unfold one
  decide

theorem Table.raw (T : Table n t m) (i : Fin t) :
    ∃ c : Eight (Fin n), ∀ j, P1.Q (evaluate (T.w j) c) ↔ j ≠ i := by
  have h (j) := (reduce _ _ _).symm.trans (T.law j i)
  by_cases hb : P1.Q (evaluate (T.w i) (base (m i) (T.c i)))
  · have ha : ¬ ((m i).restore = true ∨ P1.Q (evaluate (T.w i) (aux (T.c i)))) :=
      fun a => (h i).mp ⟨hb,a⟩ rfl
    refine ⟨aux (T.c i),fun j => ⟨?_,fun hn =>
      ((h j).mpr (Ne.symm hn)).2.resolve_left (fun e => ha (.inl e))⟩⟩
    intro e eq
    subst j
    exact ha (.inr e)
  refine ⟨base (m i) (T.c i),fun j => ⟨?_,fun hn => ((h j).mpr (Ne.symm hn)).1⟩⟩
  intro e eq
  subst j
  exact hb e

theorem Reps.row (u : Reps T U) (i : Fin t) :
    (∃ x ∈ U, ∃ a ∈ U, ∃ b ∈ U, LinearHit T i x a b) ∨ Nonempty (Grid T U i) := by
  obtain ⟨⟨x,a,r,b,y,p,w,v⟩,he⟩ := T.raw i
  obtain ⟨x',hx,ex⟩ := u.cover x
  obtain ⟨a',ha,ea⟩ := u.cover a
  obtain ⟨r',hr,er⟩ := u.cover r
  obtain ⟨b',hb,eb⟩ := u.cover b
  obtain ⟨y',hy,ey⟩ := u.cover y
  obtain ⟨p',hp,ep⟩ := u.cover p
  obtain ⟨w',hw,ew⟩ := u.cover w
  obtain ⟨v',hv,ev⟩ := u.cover v
  simp only [evaluate,ex,ea,er,eb,ey,ep,ew,ev,one_table] at he
  have dich (x a b) (h : ∀ j, j ≠ i → one (T.w j x) (T.w j a) (T.w j b)) :
      Triple T x a b ∨ LinearHit T i x a b := by
    by_cases f : one (T.w i x) (T.w i a) (T.w i b)
    · left
      intro j
      by_cases e : j = i
      · exact e.symm ▸ f
      exact h j e
    right
    exact fun j => ⟨fun hj eq => f (eq ▸ hj),h j⟩
  rcases dich x' a' r' (fun j hj => ((he j).mpr hj).1.1) with h₁|bad
  · rcases dich b' y' p' (fun j hj => ((he j).mpr hj).1.2.1) with h₂|bad
    · rcases dich x' b' w' (fun j hj => ((he j).mpr hj).1.2.2.1) with h₃|bad
      · rcases dich a' y' v' (fun j hj => ((he j).mpr hj).1.2.2.2) with h₄|bad
        · right
          refine ⟨⟨x',a',r',b',y',p',w',v',hx,ha,hr,hb,hy,hp,hw,hv,h₁,h₂,h₃,h₄,?_⟩⟩
          intro j
          constructor
          · intro g
            exact Classical.byContradiction (fun hn => ((he j).mpr hn).2 g)
          intro eq
          exact Classical.byContradiction (fun hn =>
            (he j).mp ⟨⟨h₁ j,h₂ j,h₃ j,h₄ j⟩,hn⟩ eq)
        exact .inl ⟨_,ha,_,hy,_,hv,bad⟩
      exact .inl ⟨_,hx,_,hb,_,hw,bad⟩
    exact .inl ⟨_,hb,_,hy,_,hp,bad⟩
  exact .inl ⟨_,hx,_,ha,_,hr,bad⟩

theorem Grid.link (g : Grid T U i) : CutLink T U g.r g.u := by
  intro G hg hr
  have x := hg _ hr _ g.memX _ g.memA g.top.rotate.rotate
  have b := hg _ x _ g.memB _ g.memW g.left
  exact hg _ b _ g.memU _ g.memY g.bottom.flip

theorem Sparse.grid (hs : Sparse T s) (u : Reps T U) (hi : i ∈ s) :
    Nonempty (Grid T U i) := by
  rcases u.row i with ⟨x,_,a,_,b,_,e⟩ | g
  · have q := hs.line x a b [i] (by simp)
      (fun j _ hj => (e j).mpr (fun eq => hj (List.mem_singleton.mpr eq))) i hi
    exact False.elim ((e i).mp q rfl)
  exact g

end Erasure.Star

#print axioms Erasure.Star.Reps.row
#print axioms Erasure.Star.Sparse.grid
