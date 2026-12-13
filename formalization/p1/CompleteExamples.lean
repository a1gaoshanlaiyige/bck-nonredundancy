import CompleteUpper
import Primes

/-!
# Double parabolas satisfy the complete-link hypotheses

The full, separately named model has the same finite upper bound.
Its leading coefficient is sharp along an unbounded sequence of budgets:
the last theorem uses exact inequalities of integers on both sides.
No prime number theorem or real-valued limit is used.
-/

namespace P1.Complete
open Lean.Grind

variable {n t : Nat}

/-- The classes are x,a,b,y and xa,yb,xb,ay in the numbering used in
    Witnesses.lean. The tag function requires all eight classes to use
    disjoint sets of bits; unused names may have arbitrary tags. -/
def Tagged (x a y b xa ay yb xb : Slot n t) : Prop :=
  ∃ f : Fin n → Fin 4 ⊕ Fin 4, ∀ i,
    f (x i) = .inl 0 ∧ f (a i) = .inl 1 ∧ f (b i) = .inl 2 ∧ f (y i) = .inl 3 ∧
    f (xa i) = .inr 0 ∧ f (yb i) = .inr 1 ∧ f (xb i) = .inr 2 ∧ f (ay i) = .inr 3

/-- Existence of a list in the separately named, complete-link model. -/
def Full (n t : Nat) : Prop :=
  ∃ x a y b xa ay yb xb : Slot n t,
    Corner x a b ∧ Corner a x y ∧ Corner y a b ∧ Corner b x y ∧
    Side xa x a ∧ Side ay y a ∧ Side yb y b ∧ Side xb x b ∧
    Tagged x a y b xa ay yb xb ∧ Private x a y b xa ay yb xb

theorem Tagged.separate {x a y b xa ay yb xb : Slot n t}
    (h : Tagged x a y b xa ay yb xb) : Separate xa ay yb xb := by
  obtain ⟨f,hf⟩ := h
  intro i j
  obtain ⟨_,_,_,_,e₁,e₂,e₃,e₄⟩ := hf i
  obtain ⟨_,_,_,_,u₁,u₂,u₃,u₄⟩ := hf j
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro e <;> have hh := congrArg f e <;>
    simp [e₁,e₂,e₄,u₂,u₃,u₄] at hh

theorem Full.upper (h : Full n t) : 4 * (4*t-n)^4 ≤ n^5 := by
  obtain ⟨_,_,_,_,_,_,_,_,hx,ha,hy,hb,sx,sy,sb,su,tr,hw⟩ := h
  exact complete_upper hx ha hy hb sx sy sb su tr.separate hw

theorem Full.relative (h : Full n t) : Relative n t := by
  obtain ⟨x,a,y,b,xa,ay,yb,xb,_,_,_,_,_,_,_,_,_,hw⟩ := h
  exact ⟨fun i => (x i,a i,xa i,b i,y i,yb i,xb i,ay i), hw⟩

section Geometry

variable {K : Type} [CommRing K]

private structure Raw (x a b : Cell K → Vertex K) : Prop where
  fill : ∀ i j, x i = x j → ∃ k, x k = x i ∧ a k = a i ∧ b k = b j
  unique : ∀ i j, x i = x j → a i = a j → b i = b j → i = j

private theorem rawX : Raw (K := K) X A B := by
  constructor
  · intro i j e
    refine ⟨(i.1,i.2.1,j.2.2),rfl,rfl,?_⟩
    change V i.1 j.2.2 = V j.1 j.2.2
    exact congrArg (fun g => V g j.2.2) e
  · rintro ⟨⟨x,y,z⟩,r,s⟩ ⟨⟨u,v,w⟩,j,k⟩
    simp only [X,A,B,H,V,Prod.mk.injEq]
    grind

private theorem rawA : Raw (K := K) A X Y := by
  constructor
  · intro i j e
    refine ⟨(i.1,i.2.1,j.2.2),rfl,rfl,?_⟩
    exact congrArg (fun g => V g j.2.2) e
  · exact fun _ _ _ hx hy => opposite hx hy

private theorem rawB : Raw (K := K) B X Y := by
  constructor
  · intro i j e
    refine ⟨(i.1,j.2.1,i.2.2),rfl,rfl,?_⟩
    rw [← by_edge, ← by_edge j]
    exact congrArg (fun g => H g j.2.1) e
  · exact fun _ _ _ hx hy => opposite hx hy

/-- Over Y, start from the prescribed A and backtrack by the horizontal
    parameter of the cell prescribing B. -/
private theorem rawY : Raw (K := K) Y A B := by
  constructor
  · intro i j e
    let r := j.2.1
    let g := ((A i).1-r, (A i).2.1-r*r, (A i).2.2)
    let k : Cell K := (g,r,i.2.2)
    have ha : A k = A i := by
      simp only [k,g,A,H,Prod.mk.injEq]
      grind
    have hy : Y k = Y i := congrArg (fun z => V z i.2.2) ha
    refine ⟨k,hy,ha,?_⟩
    have he : H (B k) r = H (B j) r := (by_edge k).trans
      (hy.trans (e.trans (by_edge j).symm))
    simp only [H,Prod.mk.injEq] at he
    exact Prod.ext (by grind) (Prod.ext (by grind) he.2.2)
  · rintro ⟨⟨x,y,z⟩,r,s⟩ ⟨⟨u,v,w⟩,j,k⟩
    simp only [Y,A,B,H,V,Prod.mk.injEq]
    grind

variable (v : Code (Variable K) n) (u : Code (Cell K) t)

private def vertex (l : Fin 4) (p : Cell K → Vertex K) : Slot n t :=
  fun i => v.enc (.inl (l,p (u.dec i)))

private def edge (l : Fin 4) (p : Cell K → Vertex K) (r : Cell K → K) : Slot n t :=
  fun i => v.enc (.inr (l,p (u.dec i),r (u.dec i)))

omit [CommRing K] in
private theorem enc_eq {z w : Variable K} : v.enc z = v.enc w ↔ z=w :=
  ⟨fun e => by simpa only [v.dec_enc] using congrArg v.dec e, congrArg v.enc⟩

omit [CommRing K] in
private theorem dec_eq {i j : Fin t} : u.dec i = u.dec j ↔ i=j :=
  ⟨fun e => by simpa only [u.enc_dec] using congrArg u.enc e, congrArg u.dec⟩

omit [CommRing K] in
private theorem v_eq (l : Fin 4) (p : Cell K → Vertex K) (i j : Fin t) :
    vertex v u l p i = vertex v u l p j ↔ p (u.dec i) = p (u.dec j) := by
  simp [vertex,enc_eq]

omit [CommRing K] in
private theorem e_eq (l : Fin 4) (p : Cell K → Vertex K)
    (r : Cell K → K) (i j : Fin t) :
    edge v u l p r i = edge v u l p r j ↔
      p (u.dec i) = p (u.dec j) ∧ r (u.dec i) = r (u.dec j) := by
  simp [edge,enc_eq]

omit [CommRing K] in
private theorem unpack {p q r : Cell K → Vertex K} {l j k : Fin 4}
    (hc : Raw p q r) : Corner (vertex v u l p) (vertex v u j q) (vertex v u k r) := by
  constructor
  · intro a b he
    obtain ⟨c,h₁,h₂,h₃⟩ := hc.fill _ _ ((v_eq v u _ _ _ _).mp he)
    refine ⟨u.enc c,?_⟩
    simp only [v_eq,u.dec_enc]
    exact ⟨h₁,h₂,h₃⟩
  · intro a b hp hq hr
    simp only [v_eq] at hp hq hr
    exact (dec_eq u).mp (hc.unique _ _ hp hq hr)

private theorem horizontal (g g' : Vertex K) (r r' : K) :
    (g=g' ∧ r=r') ↔ (g=g' ∧ H g r=H g' r') := by
  constructor
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,he⟩
    exact ⟨rfl,by simp only [H, Prod.mk.injEq] at he; grind⟩

private theorem vertical (g g' : Vertex K) (r r' : K) :
    (g=g' ∧ r=r') ↔ (g=g' ∧ V g r=V g' r') := by
  constructor
  · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,he⟩
    exact ⟨rfl,by simp only [V, Prod.mk.injEq] at he; grind⟩

/-- The witnesses from private_square admit unique corner completions.
    No graph or complete-link hypotheses on the field are postulated. -/
theorem full_numbered [DecidableEq K] (hs : Sidon K)
    (nv : Code (Variable K) n) (nc : Code (Cell K) t) : Full n t := by
  refine ⟨vertex nv nc 0 X,vertex nv nc 1 A,vertex nv nc 3 Y,vertex nv nc 2 B,
    edge nv nc 0 X (fun c => c.2.1), edge nv nc 3 A (fun c => c.2.2),
    edge nv nc 1 B (fun c => c.2.1), edge nv nc 2 X (fun c => c.2.2),
    unpack _ _ rawX,unpack _ _ rawA,unpack _ _ rawY,unpack _ _ rawB,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    rw [e_eq,v_eq,v_eq]
    exact horizontal _ _ _ _
  · intro i j
    rw [e_eq,v_eq,v_eq]
    exact (vertical _ _ _ _).trans and_comm
  · intro i j
    rw [e_eq,v_eq,v_eq,← by_edge,← by_edge (nc.dec j)]
    exact (horizontal _ _ _ _).trans and_comm
  · intro i j
    rw [e_eq,v_eq,v_eq]
    exact vertical _ _ _ _
  · let tag : Variable K → Fin 4 ⊕ Fin 4 :=
      Sum.elim (fun p => .inl p.1) (fun p => .inr p.1)
    refine ⟨fun j => tag (nv.dec j), ?_⟩
    intro i
    simp only [vertex,edge,nv.dec_enc]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro i
    refine ⟨fun j => assignment (nc.dec i) (nv.dec j), ?_⟩
    intro c
    change (c=i → evaluate _ (mapEight nv.enc (tuple (nc.dec c))) = target) ∧
      (c≠i → P (evaluate _ (mapEight nv.enc (tuple (nc.dec c)))))
    simp only [evaluate_map, nv.dec_enc]
    have hw := private_square hs (nc.dec i) (nc.dec c)
    simp only [Ne,dec_eq] at hw
    exact hw
end Geometry

/-- Exact size in the complete-link model with separate names for
    each vertex and each side. -/
theorem full_counts {K : Type} [CommRing K] [DecidableEq K] (hs : Sidon K)
    {q : Nat} (c : Code K q) (hp : 0 < q) :
    Full (4*q^4+4*q^3) (q^5) := by
  let pair := c.prod c hp
  let vert := c.prod pair hp
  have hv : 0 < q*(q*q) := Nat.mul_pos hp (Nat.mul_pos hp hp)
  let side := vert.prod c hv
  let four := Code.fin 4
  let vars := (four.prod vert (by decide)).sum (four.prod side (by decide))
  let cells := vert.prod pair hv
  apply full_numbered hs (vars.resize ?_) (cells.resize ?_)
  · simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [Nat.add_comm]
    ac_rfl
  · simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    ac_rfl

theorem full_odd_field {K : Type} [Field K] [DecidableEq K] (h : (2 : K) ≠ 0)
    {q : Nat} (c : Code K q) (hp : 0 < q) :
    Full (4*q^4+4*q^3) (q^5) := full_counts (field_sidon h) c hp

theorem full_prime {p : Nat} (hp : Prime p) (h : 2 < p) :
    Full (4*p^4+4*p^3) (p^5) := by
  letI : NeZero p := ⟨by omega⟩
  exact full_counts (prime_sidon hp h) (Code.fin p) (by omega)

/-! ## Comparison of the leading constants (integer powers only)

For n>0 consider 4^5 t^4/n^5. For any positive integer D the ratio is
at most ((D+1)/D)^4 once n ≥ 4D^4. It is at least (D/(D+1))^5 on an
unbounded sequence of examples. These are two different quantifiers.
In particular the second theorem is not a lower bound at every n.
-/

theorem Full.upper_ratio (h : Full n t) (D : Nat) (hn : 4*D^4 ≤ n) :
    D^4 * (4^5 * t^4) ≤ (D+1)^4 * n^5 := by
  let z := max (4*t-n) (D*n)
  have hz : 4*z^4 ≤ n^5 := by
    unfold z
    rcases Nat.le_total (D*n) (4*t-n) with he | he
    · rw [Nat.max_eq_left he]
      exact h.upper
    · rw [Nat.max_eq_right he,Nat.mul_pow,←Nat.mul_assoc, Nat.pow_succ n 4,
        Nat.mul_comm (n^4)]
      exact Nat.mul_le_mul_right _ hn
  have hv : D*(4*t) ≤ (D+1)*z := by
    have he := Nat.mul_le_mul_left D
      (show 4*t ≤ z+n by unfold z; omega)
    have he' : D*n ≤ z := Nat.le_max_right _ _
    rw [Nat.mul_add] at he
    rw [Nat.succ_mul D]
    omega
  calc
    _ = 4*(D*(4*t))^4 := by
      rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_succ 4 4]
      ac_rfl
    _ ≤ 4*((D+1)*z)^4 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hv 4)
    _ = (D+1)^4 * (4*z^4) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hz

theorem sharp_examples (D L : Nat) :
    ∃ n t : Nat, L < n ∧ Full n t ∧ D^5 * n^5 ≤ (D+1)^5 * (4^5*t^4) := by
  obtain ⟨p,hp,hb⟩ := large_prime (2+D+L)
  have h₀ : 2 < p := by omega
  have h₁ : p ≤ p^4 := Nat.le_pow (by decide)
  have he : D*p^3 ≤ p^4 := by
    rw [Nat.pow_succ p 3, Nat.mul_comm (p^3)]
    exact Nat.mul_le_mul_right _ (by omega)
  have hv : D*(4*p^4+4*p^3) ≤ (D+1)*(4*p^4) := by
    rw [Nat.mul_add,Nat.mul_left_comm D 4 (p^3),Nat.succ_mul D]
    omega
  refine ⟨_, _, by exact show L < 4*p^4+4*p^3 by omega, full_prime hp h₀, ?_⟩
  rw [←Nat.mul_pow, ←Nat.pow_mul p 5 4, show (5:Nat)*4=4*5 by decide,
      Nat.pow_mul, ←Nat.mul_pow 4, ←Nat.mul_pow]
  exact Nat.pow_le_pow_left hv 5

end P1.Complete

#print axioms P1.Complete.Full.upper
#print axioms P1.Complete.Full.relative
#print axioms P1.Complete.full_counts
#print axioms P1.Complete.full_odd_field
#print axioms P1.Complete.full_prime
#print axioms P1.Complete.Full.upper_ratio
#print axioms P1.Complete.sharp_examples
