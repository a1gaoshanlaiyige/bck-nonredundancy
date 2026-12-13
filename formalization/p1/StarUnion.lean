import StarNeighborhood

/-!
# Finite incidence charges

All bounds count labels, using subset and disjointness arguments on
lists. The union of the open neighbourhoods of h vertices in the
giant loses at most six for each pair of vertices.
-/

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

variable {A B : Type}

def tally (r : List A) (f : A → Nat) : Nat :=
  (r.map f).sum

@[simp] theorem tally_nil (f : A → Nat) : tally [] f = 0 := rfl

@[simp] theorem tally_cons (x : A) (r : List A) (f : A → Nat) :
    tally (x::r) f = f x + tally r f := by simp [tally]

theorem tally_const (r : List A) (c : Nat) :
    tally r (fun _ => c) = r.length*c := by
  induction r with
  | nil => simp
  | cons x r ih => simp [ih,Nat.add_mul,Nat.add_comm]

theorem tally_scale (r : List A) (f : A → Nat) (c : Nat) :
    tally r (fun a => c*f a) = c*tally r f := by
  induction r with
  | nil => simp
  | cons x r ih => simp [ih,Nat.mul_add]

theorem tally_plus (r : List A) (f g : A → Nat) :
    tally r (fun a => f a + g a) = tally r f + tally r g := by
  induction r with
  | nil => simp
  | cons x r ih => rw [tally_cons,tally_cons,tally_cons,ih]; omega

theorem tally_mono {r : List A} {f g : A → Nat} (h : ∀ a ∈ r, f a ≤ g a) :
    tally r f ≤ tally r g := by
  induction r with
  | nil => simp
  | cons x r ih =>
    exact Nat.add_le_add (h x (by simp))
      (ih (fun _ e => h _ (List.mem_cons_of_mem _ e)))

theorem tally_subset {r l : List A} (nd : r.Nodup) (sub : r ⊆ l) (f : A → Nat) :
    tally r f ≤ tally l f := by
  classical
  induction r generalizing l with
  | nil => simp
  | cons x r ih =>
    obtain ⟨fr,dr⟩ := List.nodup_cons.mp nd
    obtain ⟨l₁,l₂,he⟩ := List.append_of_mem (sub (show x ∈ x::r by simp))
    subst l
    have sb : r ⊆ l₁++l₂ := by
      intro y hy
      have gy := sub (List.mem_cons_of_mem _ hy)
      simp at gy ⊢
      grind
    have q := ih dr sb
    simp [tally] at q ⊢
    omega

theorem tally_merge (r l : List A) (f : A → Nat) :
    tally (r++l) f = tally r f + tally l f := by simp [tally]

theorem tally_partition {r l : List A} (nd : r.Nodup) (f : A → Nat) :
    tally r f ≤ tally l f + tally (without r l) f := by
  rw [←tally_merge]
  exact tally_subset nd (omit_cover _ _) _

theorem tally_count (r : List (Fin n)) (nd : r.Nodup) (tags : List (Fin n)) :
    tally r (fun x => tags.count x) ≤ tags.length := by
  induction tags with
  | nil => simpa using tally_const r 0
  | cons x tags ih =>
    let f (y : Fin n) := if x = y then 1 else 0
    have weight : tally r f ≤ 1 := by
      clear ih
      induction r with
      | nil => simp
      | cons a l ih =>
        obtain ⟨fr,dr⟩ := List.nodup_cons.mp nd
        rw [tally_cons]
        by_cases h : x = a
        · subst a
          have u := tally_mono (r := l) (f := f) (g := fun _ => 0)
            (fun y hy => by simp [f,show x ≠ y from fun e => fr (e.symm ▸ hy)])
          rw [tally_const,Nat.mul_zero] at u
          rw [show f x = 1 by simp [f]]; omega
        simpa [f,h] using ih dr
    have same : (fun y => (x::tags).count y) = (fun y => f y + tags.count y) := by
      funext y
      simp [List.count_cons,f,Nat.add_comm]
    rw [same,tally_plus,List.length_cons]
    omega

theorem tally_cover {r : List A} {l : List B} {R : A → B → Prop}
    (nd : r.Nodup) (cover : ∀ a ∈ r, ∃ b ∈ l, R a b)
    (cost : B → Nat) (h : ∀ b ∈ l, (keep r fun a => R a b).length ≤ cost b) :
    r.length ≤ tally l cost := by
  let chunks (b) := keep r (fun a => R a b)
  have ub := size_of_subset nd (r := l.flatMap chunks) (fun a ha => by
    obtain ⟨b,hb,e⟩ := cover _ ha
    exact List.mem_flatMap.mpr ⟨b,hb,kept.mpr ⟨ha,e⟩⟩)
  apply Nat.le_trans ub
  clear cover ub
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.flatMap_cons,List.length_append,tally_cons]
    exact Nat.add_le_add (h b (by simp)) (ih (fun _ f => h _ (List.mem_cons_of_mem _ f)))

noncomputable def linkUnion (E : List (Edge n)) (G H : List (Fin n)) :=
  keep G (fun x => ∃ z ∈ H, Adj E z x)

theorem linkUnion_at {H : List (Fin n)} :
    x ∈ linkUnion E G H ↔ x ∈ G ∧ ∃ z ∈ H, Adj E z x := kept

theorem Giant.covered (J : Giant T U G k) (P : Pool T G E) {H : List (Fin n)}
    (zh : z ∈ G) (sub : H ⊆ G) (fr : z ∉ H) :
    2*deg E z + (linkUnion E G H).length ≤ (linkUnion E G (z::H)).length + 6*H.length := by
  obtain ⟨I⟩ := P.index z
  let L := linkUnion E G H
  let r := keep I.leaves fun x => x ∈ L
  have inc : r ⊆ I.leaves := List.filter_sublist.subset
  have nd : r.Nodup := List.filter_sublist.nodup (I.nd P)
  have pay : r.length ≤ H.length*6 := by
    rw [←tally_const]
    apply tally_cover (R := fun a b => Adj E b a) nd
    · intro a ha
      exact (linkUnion_at.mp (kept.mp ha).2).2
    intro w hw
    apply J.common P zh (sub hw) (fun e => fr (e.symm ▸ hw)) (List.filter_sublist.nodup nd)
    exact fun x hx => ⟨(I.adj P).mp (inc (kept.mp hx).1),(kept.mp hx).2⟩
  have total : (L ++ without I.leaves r).length ≤ (linkUnion E G (z::H)).length := by
    apply size_of_subset
    · apply List.nodup_append.mpr
      refine ⟨List.filter_sublist.nodup J.conn.nd,omit_nd _ (I.nd P),?_⟩
      intro x hx y hy eq
      subst y
      exact (omitted.mp hy).2 (kept.mpr ⟨(omitted.mp hy).1,hx⟩)
    intro x hx
    apply linkUnion_at.mpr
    rcases List.mem_append.mp hx with g|g
    · obtain ⟨xg,w,hw,a⟩ := linkUnion_at.mp g
      exact ⟨xg,_,List.mem_cons_of_mem _ hw,a⟩
    have a := (I.adj P).mp (omitted.mp g).1
    exact ⟨a.mem P,z,by simp,a⟩
  rw [List.length_append] at total
  have len := omit_len (I.nd P) nd inc
  rw [I.len] at len
  unfold L at total
  omega

theorem Giant.tally_degree (J : Giant T U G k) (P : Pool T G E)
    {H : List (Fin n)} (nd : H.Nodup) (sub : H ⊆ G) :
    tally H (deg E) ≤ k + 1 + 3*Anchor.bin H.length := by
  have total : 2*tally H (deg E) ≤ (linkUnion E G H).length + 6*Anchor.bin H.length := by
    induction H with
    | nil => simp
    | cons z H ih =>
      obtain ⟨fr,d⟩ := List.nodup_cons.mp nd
      have s : H ⊆ G := fun _ h => sub (List.mem_cons_of_mem _ h)
      have a := ih d s
      have q := J.covered P (sub (show z ∈ z::H by simp)) s fr
      rw [tally_cons,List.length_cons,Anchor.bin_add,show Anchor.bin 1 = 0 by decide,Nat.mul_one]
      omega
  have cnt := size_of_subset (show (linkUnion E G H).Nodup from
    List.filter_sublist.nodup J.conn.nd) (show linkUnion E G H ⊆ G from List.filter_sublist.subset)
  have := J.size
  omega

end Erasure.Star

#print axioms Erasure.Star.Giant.tally_degree
