import StarPayments

/-!
# A rectangular quadratic bound

Pay once for each diagonal or unordered pair of residual labels, and
once for each residual label paired with each extra chart parameter.
A free constant is unnecessary: the diagonal controls the entire row
of a quadratic form on the chart. This counts even the rows with no
wedge certificate of any kind.
-/

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

variable {X F W B R : List (Fin n)} {i : Fin t} {q : Nat} {r : List (Fin t)}

namespace Form
open P1.Trace P1.Dynamic

theorem rectangle (nd : r.Nodup)
    (charge : ∀ i ∈ r, ∃ x ∈ R, ∃ y ∈ V, Spot T i x y)
    (chart : ChartOn T (List.finRange t) V (R++B)) :
    r.length ≤ Anchor.bin (R.length+1) + R.length * B.length := by
  let s := List.finRange t
  let pass := fun (i : Fin t) (F : Data n) =>
    Valid T s F ∧ ∀ x ∈ R, ∀ y ∈ V, Spot T i x y → matrix F x y = 0
  let hit := fun (i : Fin t) (F : Data n) =>
    Valid T s F ∧ ∃ x ∈ R, ∃ y ∈ V, Spot T i x y ∧ matrix F x y ≠ 0
  have h₀ := valid_closed T s
  have add (i f g c) (hf : hit i f) (hg : pass i g) : hit i (axpy f g c) := by
    obtain ⟨x,hx,y,hy,p,z⟩ := hf.2
    refine ⟨h₀.2 _ _ _ hf.1 hg.1,x,hx,y,hy,p,?_⟩
    change matrix f x y + c * matrix g x y ≠ 0
    rw [hg.2 x hx y hy p,Rat.mul_zero,Rat.add_zero]
    exact z
  have closed (i) : Closed (pass i) := by
    refine ⟨⟨h₀.1,fun _ _ _ _ _ => rfl⟩,?_⟩
    intro f g c hf hg
    refine ⟨h₀.2 _ _ _ hf.1 hg.1,?_⟩
    intro x hx y hy p
    change matrix f x y + c * matrix g x y = 0
    rw [hg.2 _ hx _ hy p,hf.2 _ hx _ hy p,Rat.mul_zero,Rat.add_zero]
  have val (i j : Fin t) (x y) (p : Spot T i x y) :
      matrix (feature (row T j)) x y = 0 ↔ j ≠ i := by
    rw [Ne,←p j]
    cases hr : T.w j x <;> cases hu : T.w j y <;>
      simp [matrix,feature,row,bit,hr,hu] <;> grind
  have tri : Tri pass hit r (fun i => feature (row T i)) := by
    intro i hi
    obtain ⟨x,hx,y,hy,p⟩ := charge i hi
    have ok := square T (List.mem_finRange i)
    exact ⟨⟨ok,x,hx,y,hy,p,fun e => (val _ _ _ _ p).mp e rfl⟩,
      fun j _ hj => ⟨ok,fun _ _ _ _ q => (val _ _ _ _ q).mpr (by omega)⟩⟩
  let L := slots R ++ (Anchor.box R B).map some
  obtain ⟨l,F,_,_,len,hf,hz⟩ := clear_tri pass hit closed add r nd _ tri L
  have empty : l = [] := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (List.length_pos_iff.mpr hn)
    obtain ⟨valid,x,hx,y,hy,_,no⟩ := (hf i hi).1
    have paid (a) (ha : a ∈ R) : matrix (F i) x a = 0 := by
      rcases slots_mem R hx ha with hv|hv
      · exact hz _ hi _ (List.mem_append.mpr (.inl hv))
      exact (valid.sym x a).trans (hz _ hi _ (List.mem_append.mpr (.inl hv)))
    apply no
    apply chart _ (valid.col_tangent (paid x hx)) _ y hy
    intro a ha
    rcases List.mem_append.mp ha with part|part
    · exact paid _ part
    have hit : (x,a) ∈ Anchor.box R B :=
      List.mem_flatMap.mpr ⟨_,hx,List.mem_map.mpr ⟨_,part,rfl⟩⟩
    exact hz _ hi _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,hit,rfl⟩)))
  unfold L at len
  rw [empty,List.length_nil,List.length_append,slots_length,List.length_map,
    Anchor.box_size] at len
  omega

end Form

theorem Chief.rectangle (J : Giant T U G k) (P : Pool T G E) (C : Chief G E k z q)
    (hs : Sparse T s) (nd : r.Nodup) (sub : r ⊆ s)
    (miss : ∀ i ∈ r, ¬Through T G z i) :
    2*r.length ≤ 12*(q*q)+38*q+16 := by
  obtain ⟨I⟩ := P.index z
  let A := z::I.leaves
  let R := without U A
  let W := without G I.leaves
  let O := without U G
  have zero : Active T G E z W W := Active.start P C.root I J.conn.nd
  obtain ⟨V,F,L,_,incl,ready,fee⟩ := zero.collect J P
  let B := z::without F W
  have bill : r.length ≤ Anchor.bin (R.length+1) + R.length * B.length := by
    apply Form.rectangle (V := V ++ O) nd
      (fun i h => L.payment J P I ready hs (sub h) (miss i h))
    intro f hf hz
    obtain ⟨r₀,b₀⟩ := zero_append.mp hz
    have clear : Zero F f := by
      intro x hx
      by_cases old : x ∈ W
      · by_cases eq : x = z
        · exact b₀ x (List.mem_cons.mpr (.inl eq))
        obtain ⟨seen,off⟩ := omitted.mp old
        exact r₀ x (omitted.mpr ⟨J.sub seen,fun a => off ((List.mem_cons.mp a).resolve_left eq)⟩)
      exact b₀ _ (List.mem_cons_of_mem _ (omitted.mpr ⟨hx,old⟩))
    refine zero_append.mpr ⟨L.ex.chart _ hf clear,?_⟩
    intro x hx
    obtain ⟨seen,off⟩ := omitted.mp hx
    exact r₀ x (omitted.mpr ⟨seen,fun h => off ((I.expose P C.root).sub h)⟩)
  have small : R.length ≤ 2*q+1 := by
    have e := I.expose P C.root
    have a := omit_len J.reps.nd e.nd (e.sub.trans J.sub)
    have b := J.left
    have c := C.size
    rw [List.length_cons,I.len] at a
    unfold R A
    omega
  have extra : B.length ≤ 2*q+7 := by
    have a := omit_len L.nd zero.nd incl
    have b := omit_len J.conn.nd (I.nd P) (show I.leaves ⊆ G from
      fun x h => ((I.adj P).mp h).mem P)
    have c := J.size
    have d := C.size
    rw [I.len] at b
    change 2 * deg E z + W.length = G.length at b
    unfold B
    rw [List.length_cons]
    omega
  have a := Anchor.bin_mono (Nat.add_le_add_right small 1)
  have b := Nat.mul_le_mul small extra
  have v := bin_eq (2*q+1+1)
  rw [show (2*q+1+1)*(2*q+1+1) = 4*(q*q)+8*q+4 by grind] at v
  rw [show (2*q+1)*(2*q+7) = 4*(q*q)+16*q+7 by grind] at b
  omega

theorem Chief.shortfall (J : Giant T U G k) (P : Pool T G E) (C : Chief G E k z q)
    (hs : Sparse T s) (nd : s.Nodup) (loss : t ≤ s.length + 15) :
    let W := keep s (Through T G z)
    W.Nodup ∧ W ⊆ s ∧ (∀ i ∈ W, Through T G z i) ∧
      2*Anchor.bin k ≤ 2*W.length + 12*(q*q)+38*q+46 ∧
      2*(k*q) ≤ 13*(q*q)+39*q+46 := by
  intro W
  have nw : W.Nodup := List.filter_sublist.nodup nd
  have part : W ⊆ s := List.filter_sublist.subset
  have on : ∀ i ∈ W, Through T G z i := fun _ h => (kept.mp h).2
  have pay := C.rectangle J P hs (omit_nd W nd) (omit_sub _ _)
    (fun i h g => (omitted.mp h).2 (kept.mpr ⟨(omitted.mp h).1,g⟩))
  have total := omit_len nd nw part
  have left := P.through hs nw part on
  have a := J.large
  have e := C.size
  have b := bin_eq k
  have d := bin_eq (deg E z)
  have eq : deg E z * deg E z + 2*(k*q) = k*k + q*q := by rw [←e]; grind
  exact ⟨nw,part,on,by omega,by omega⟩

end Erasure.Star

#print axioms Erasure.Star.Form.rectangle
#print axioms Erasure.Star.Chief.shortfall
