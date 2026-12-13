import StarHot
namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

variable {X F W B : List (Fin n)} {i : Fin t} {q : Nat}

variable {r : List (Fin t)}


open P1.Trace

namespace Form
open P1.Dynamic
theorem cover_signals (Z : Tight T G k) (J : Giant T U G k)
    (nd : r.Nodup)
    (charge : ∀ i ∈ r, ∃ x, Hot T G x ∧ ∃ y, Hot T G y ∧ Spot T i x y) :
    r.length ≤ 106 := by
  obtain ⟨B,cap,chart⟩ := Z.heat J
  let s := List.finRange t
  let pass := fun (i : Fin t) (F : Data n) =>
    Valid T s F ∧ ∀ x, Hot T G x → ∀ y, Hot T G y → Spot T i x y → matrix F x y = 0
  let hit := fun (i : Fin t) (F : Data n) =>
    Valid T s F ∧ ∃ x, Hot T G x ∧ ∃ y, Hot T G y ∧ Spot T i x y ∧ matrix F x y ≠ 0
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
  let L := none::slots B
  obtain ⟨l,F,_,_,len,hf,hz⟩ := clear_tri pass hit closed add r nd _ tri L
  have empty : l = [] := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (List.length_pos_iff.mpr hn)
    obtain ⟨valid,x,hx,y,hy,_,no⟩ := (hf i hi).1

    have v (a) (ha : a ∈ B) (b) (hb : b ∈ B) : matrix (F i) a b = 0 := by
      rcases slots_mem B ha hb with h|h
      · exact hz _ hi _ (List.mem_cons_of_mem _ h)
      exact (valid.sym a b).trans (hz _ hi _ (List.mem_cons_of_mem _ h))
    have hd := chart _ (valid.lin_tangent (hz _ hi _ List.mem_cons_self))
      (fun a ha => v a ha a ha)
    have rows (a) (ha : a ∈ B) :=
      chart _ (valid.col_tangent (v a ha a ha)) (v a ha)
    exact no (chart _ (valid.col_tangent (hd x hx))
      (fun a ha => (valid.sym x a).trans (rows a ha x hx)) y hy)
  unfold L at len
  rw [empty,List.length_nil,List.length_cons,slots_length] at len
  have f := Anchor.bin_mono (Nat.add_le_add_right cap 1)
  rw [show Anchor.bin (14+1) = 105 by decide] at f
  omega
end Form

theorem Tight.thermal (Z : Tight T G k) (J : Giant T U G k) (P : Pool T G E)
    {a : Nat} (hs : Sparse T s) (nd : s.Nodup) (loss : t ≤ s.length + a) :
    2*Anchor.bin k ≤ 2*tally G (price E)+218+2*a := by
  let r := keep s (Wedge T G)
  have nr : r.Nodup := List.filter_sublist.nodup nd
  have sub : r ⊆ s := List.filter_sublist.subset
  have pay : r.length ≤ tally G (price E) := P.total hs nr sub (fun _ h => (kept.mp h).2)
  let D := without s r
  let A := keep D (Inner T U G)
  let O := without U G
  have d : D.Nodup := omit_nd _ nd
  have na : A.Nodup := List.filter_sublist.nodup d
  have use : A ⊆ D := List.filter_sublist.subset
  have bill : A.length ≤ 106 := by
    apply Form.cover_signals Z J na
    intro i hi
    obtain ⟨g,hg⟩ := (kept.mp hi).2
    obtain ⟨seen,miss⟩ := omitted.mp (use hi)
    have p : Signal T G g.r g.u :=
      ⟨U,i,g,s,J.shut,hg,hs,seen,fun w => miss (kept.mpr ⟨seen,w⟩),rfl,rfl⟩
    exact ⟨_,⟨_,p⟩,_,⟨_,p.flip⟩,g.spot⟩
  have outer : (without D A).length ≤ Anchor.bin O.length := by
    apply PairCharge.count _ (omit_nd A d) O (Spot T)
      (fun _ _ _ h => h.flip) _ (fun _ _ _ _ _ _ h g => h.only g)
    intro i hi
    obtain ⟨seen,out⟩ := omitted.mp hi
    have h := (omitted.mp seen).1
    obtain ⟨g⟩ := hs.grid J.reps h
    have off : g.r ∉ G := fun f => out (kept.mpr ⟨seen,⟨g,f⟩⟩)
    exact ⟨_,omitted.mpr ⟨g.memR,off⟩,_,omitted.mpr
      ⟨g.memU,fun h => off ((Form.link g _ J.shut).mpr h)⟩,g.spot.ne hs h,g.spot⟩
  have a := Nat.le_trans outer (Anchor.bin_mono (Z.scale J).2)
  rw [show Anchor.bin 3 = 3 by decide] at a
  have b := omit_len nd nr sub
  have c := omit_len d na use
  have e := J.large
  change r.length + D.length = s.length at b
  omega


/-- Split off the exterior cases before choosing an affine chart. -/
theorem Giant.thin (J : Giant T U G k) (full : 2*k ≤ G.length) :
    ∃ s : List (Fin t), s.Nodup ∧ t ≤ s.length + 9 ∧ Sparse T s := by
  obtain ⟨D,sub,h,c⟩ := J.conn.chart (List.finRange t)
  let W := D ++ without U G
  have part : W ⊆ U := fun _ hx => (List.mem_append.mp hx).elim
    (fun h => J.sub (sub h)) (fun h => (omitted.mp h).1)
  have chart : ChartOn T (List.finRange t) U W := by
    intro f hf hz x hx
    obtain ⟨h₁,h₂⟩ := zero_append.mp hz
    exact (List.mem_append.mp (omit_cover U G hx)).elim (h _ hf h₁ x) (h₂ x)
  have len := omit_len J.reps.nd J.conn.nd J.sub
  have size := J.left
  exact J.trim_dense_step (P1.Ordered.indices t) part chart (by simp) (by
    unfold W
    rw [List.length_append,List.length_finRange]
    omega)

open Active in
theorem Tight.narrow (Z : Tight T G k) (J : Giant T U G k) (P : Pool T G E) {V D : List (Fin n)} (R : Active T G E z V D) :
    ∃ X F, Active T G E z X F ∧ V ⊆ X ∧ D ⊆ F ∧ Filled E z X ∧
      2*F.length + V.length ≤ 4*D.length+2 := by
  by_cases done : Filled E z V
  · have c := Z.short J R.ex
    exact ⟨_,_,R,List.Subset.refl _,List.Subset.refl _,done,by omega⟩
  obtain ⟨Y,L,E',sub,inside,grow,fee,c⟩ := R.crossing P done
  have small := size_of_subset E'.ex.nd E'.ex.sub
  obtain ⟨X,F,r,s,f,ok,fin⟩ := Z.narrow J P E'
  exact ⟨X,F,r,sub.trans s,inside.trans f,ok,by omega⟩
termination_by G.length - V.length
decreasing_by omega

theorem Tight.rebate (Z : Tight T G k) (J : Giant T U G k) (P : Pool T G E) (C : Chief G E k z q)
    (hs : Sparse T s) (nd : r.Nodup) (sub : r ⊆ s)
    (miss : ∀ i ∈ r, ¬Through T G z i) :
    ∃ b : Nat, b ≤ q+3 ∧ (G.length ≤ 2*k+1 → b ≤ q+2) ∧
      2*r.length ≤ 4*(q*q)+6*q+2+2*((2*q+1)*b) := by
  obtain ⟨I⟩ := P.index z
  let A := z::I.leaves
  let R := without U A
  let W := without G I.leaves
  let O := without U G
  have zero : Active T G E z W W := Active.start P C.root I J.conn.nd
  obtain ⟨V,F,L,_,incl,ready,fee⟩ := Z.narrow J P zero
  let B := z::without F W
  have bill : r.length ≤ Anchor.bin (R.length+1) + R.length * B.length := by
    apply Form.rectangle (V := V ++ O) nd
      (fun i h => L.closePay J P I ready hs (sub h) (miss i h))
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
  have extra : B.length ≤ q+3 ∧ (G.length ≤ 2*k+1 → B.length ≤ q+2) := by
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
  refine ⟨_,extra.1,extra.2,?_⟩
  have b := Nat.mul_le_mul_right B.length small
  have v := bin_eq (2*q+1+1)
  rw [show (2*q+1+1)*(2*q+1+1) = 4*(q*q)+8*q+4 by grind] at v
  omega


theorem Tight.seven (Z : Tight T G k) (J : Giant T U G k) (P : Pool T G E)
    (C : Chief G E k z q) (hq : 6 ≤ q) : 7 ≤ q := by
  by_cases d : q = 6
  · subst q
    have trim : ∃ s, s.Nodup ∧ t ≤ s.length+15 ∧ Sparse T s ∧
        (2*k ≤ G.length → t ≤ s.length+9) := by
      by_cases full : 2*k ≤ G.length
      · obtain ⟨s,a,b,c⟩ := J.thin full
        exact ⟨s,a,by omega,c,fun _ => b⟩
      obtain ⟨s,a,b,c⟩ := J.trim
      exact ⟨s,a,b,c,fun h => False.elim (full h)⟩
    obtain ⟨s,nd,loss,hs,discount⟩ := trim
    let W := keep s (Through T G z)
    have nw : W.Nodup := List.filter_sublist.nodup nd
    have sub : W ⊆ s := List.filter_sublist.subset
    have on : ∀ i ∈ W, Through T G z i := fun _ h => (kept.mp h).2
    obtain ⟨b,hi,lo,pay⟩ := Z.rebate J P C hs (omit_nd W nd) (omit_sub _ _)
      (fun i h g => (omitted.mp h).2 (kept.mpr ⟨(omitted.mp h).1,g⟩))
    have total := omit_len nd nw sub
    have left := P.through hs nw sub on
    have a := J.large
    have e := C.size
    have u := bin_eq k
    have v := bin_eq (deg E z)
    have sq : deg E z * deg E z + 12*k = k*k + 36 := by rw [←e]; grind
    have := J.threshold
    omega
  omega

end Erasure.Star
#print axioms Erasure.Star.Tight.thermal
#print axioms Erasure.Star.Tight.seven
