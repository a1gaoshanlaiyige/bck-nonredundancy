import StarIncrement

/-!
# Bursts of forced labels

A fork exposing two new labels, followed by forced single labels,
can only close an edge on a single-label step by using a previously
added label of that same burst. Since two labels determine an edge,
the first single closes at most two edges, the next three and the
last four. No orientation of the hypergraph is chosen in advance.
-/

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

variable {X F W B : List (Fin n)} {i : Fin t} {q : Nat}

variable {r : List (Fin t)}


open P1.Trace

noncomputable def within (E : List (Edge n)) (V : List (Fin n)) :=
  keep E (Inside V)

theorem within_mem : e ∈ within E V ↔ e ∈ E ∧ Inside V e := kept

theorem within_nd (P : Pool T G E) (V : List (Fin n)) :
    (within E V).Nodup := List.filter_sublist.nodup P.nd

theorem charge_single (P : Pool T G E) (beginning : ¬ Saving T G X)
    (nx : X.Nodup) (nd : V.Nodup) (sub : X ⊆ V) (fresh : a ∉ V) :
    (within E (a::V)).length + X.length ≤ (within E V).length + V.length := by
  let M := without (within E (a::V)) (within E V)
  have active (e) (h : e ∈ M) : Ordinary T G e ∧ e a := by
    obtain ⟨he,miss⟩ := omitted.mp h
    obtain ⟨mem,inside⟩ := within_mem.mp he
    refine ⟨(P.mem _).mp mem,?_⟩
    apply Classical.byContradiction
    intro no
    exact miss (within_mem.mpr ⟨mem,fun u hu =>
      (List.mem_cons.mp (inside _ hu)).resolve_left (fun f => no (f ▸ hu))⟩)
  have charge : M.length ≤ (without V X).length := by
    apply disjoint_charge M _ (fun e x => e x ∧ a ≠ x) (omit_nd _ (within_nd P _))
    · intro e he
      obtain ⟨h,ea⟩ := active _ he
      obtain ⟨x,b,l⟩ := h.at_vertex ea
      have inc := (within_mem.mp (omitted.mp he).1).2
      have xv := (List.mem_cons.mp (inc _ l.rotate.here)).resolve_left l.xa.symm
      have bv := (List.mem_cons.mp (inc _ l.rotate.rotate.here)).resolve_left l.xb.symm
      by_cases old : x ∈ X
      · have out : b ∉ X := fun g => beginning ⟨x,old,a,l.hx,
          (fun h => fresh (sub h)),b,List.mem_cons_of_mem _ g,l.line.rotate.flip⟩
        exact ⟨b,omitted.mpr ⟨bv,out⟩,l.rotate.rotate.here,l.xb⟩
      exact ⟨x,omitted.mpr ⟨xv,old⟩,l.rotate.here,l.xa⟩
    intro e he f hf x w w'
    exact P.sep.unique (active _ he).1 (active _ hf).1 (active _ he).2 w.1
      (active _ hf).2 w'.1 w.2
  have len := omit_len nd nx sub
  have bound := size_of_subset (within_nd P (a::V)) (omit_cover (within E (a::V)) (within E V))
  rw [List.length_append] at bound
  unfold M at charge
  omega

theorem charge_fork (P : Pool T G E) (no : ¬Saving T G V)
    (A : ArmAt T G e x a b) (fa : a ∉ V) (fb : b ∉ V) :
    (within E (b::a::V)).length ≤ (within E V).length + 1 := by
  have sub : within E (b::a::V) ⊆ e::within E V := by
    intro f hf
    obtain ⟨h,seen⟩ := within_mem.mp hf
    exact List.mem_cons.mpr ((Forks.close no P.sep A ((P.mem _).mp h) seen fa fb).imp_right
      (fun g => within_mem.mpr ⟨h,g⟩))
  exact size_of_subset (within_nd P _) sub

theorem Tight.sharp_burst (Z : Tight T G k) (J : Giant T U G k) (P : Pool T G E)
    {V D B H X : List (Fin n)} {L : List (Edge n)}
    (R : Forks T G z V D B H L) (nx : X.Nodup) (part : X ⊆ V)
    (first : ¬Saving T G X) (age : V.length ≤ X.length+B.length+2)
    (size : 2*L.length+1+B.length = V.length)
    (cost : (within E V).length ≤ L.length+2*B.length+Anchor.bin B.length) :
    3*E.length+3 ≤ G.length+k+25 ∧
      (G.length < 2*k → 3*E.length+3 ≤ G.length+k+23) := by
  have cap := Z.short J R.ex
  have bal := R.balance
  have ub : B.length ≤ 3 := by omega
  by_cases done : G ⊆ V
  · have short := size_of_subset R.ex.nd R.ex.sub
    have lim := J.size
    have paid : E ⊆ within E V :=
      fun _ h => within_mem.mpr ⟨h,fun _ g => done (((P.mem _).mp h).in_G g)⟩
    have bill := size_of_subset P.nd paid
    have b := Anchor.bin_mono ub
    rw [show Anchor.bin 3=3 by decide] at b
    omega
  have short := strict_sub R.ex.nd R.ex.sub done
  by_cases save : Saving T G V
  · obtain ⟨x,hx,a,ha,fa,b,hb,l⟩ := save
    have price := charge_single P first nx R.ex.nd part fa
    have fee := Anchor.bin_add B.length 1
    rw [show Anchor.bin 1=0 by decide,Nat.mul_one] at fee
    exact Z.sharp_burst J P (R.single hx ha fa hb l) nx (List.subset_cons_of_subset _ part) first
      (by simp only [List.length_cons];omega)
      (by simp only [List.length_cons];omega)
      (by simp only [List.length_cons];omega)
  obtain ⟨x,hx,a,ha,fa,b,hb,l⟩ := J.conn.cross _ R.ex.nd R.ex.sub R.ex.pos done
  have fresh : b ∉ a::V := fun g => save ⟨x,hx,a,ha,fa,b,g,l⟩
  have fb : b ∉ V := fun g => fresh (List.mem_cons_of_mem _ g)
  have A : ArmAt T G (tri x a b) x a b := ⟨R.ex.sub hx,ha,hb,
    fun h => fa (h ▸ hx),fun h => fb (h ▸ hx),
    fun h => fresh (List.mem_cons.mpr (.inl h.symm)),l,fun _ => Iff.rfl⟩
  have price := charge_fork P save A fa fb
  have old : V ⊆ b::a::V :=
    List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (List.Subset.refl V))
  exact Z.sharp_burst J P (R.fork save P.sep hx ha fa hb l) R.ex.nd old save
    (by simp only [List.length_cons];omega)
    (by simp only [List.length_cons];omega)
    (by simp only [List.length_cons];omega)
termination_by G.length - V.length
decreasing_by all_goals simp only [List.length_cons] <;> omega

theorem Tight.excess (Z : Tight T G k) (J : Giant T U G k) (P : Pool T G E) :
    3*E.length+3 ≤ G.length+k+25 ∧
      (G.length < 2*k → 3*E.length+3 ≤ G.length+k+23) := by
  obtain ⟨z,hz⟩ := List.exists_mem_of_length_pos J.conn.pos
  have empty : within E [z] = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨h,seen⟩ := within_mem.mp he
    obtain ⟨x,a,b,l⟩ := (P.mem _).mp h
    exact l.xa ((List.mem_singleton.mp (seen _ l.here)).trans
      (List.mem_singleton.mp (seen _ l.rotate.here)).symm)
  exact Z.sharp_burst J P (Forks.start T hz) (X:=[]) (by simp) (by simp)
    (by simp [Saving]) (by simp) rfl (by rw [empty];simp)

theorem Tight.edges (Z : Tight T G k) (J : Giant T U G k) (P : Pool T G E) :
    E.length ≤ k + 8 := by
  have := (Z.excess J P).1
  have cap := J.size
  omega

theorem isolate_fixed (J : Giant T U G k) (P : Pool T G E)
    (hx : x ∈ G) (zero : deg E x = 0) :
    ∃ b : Bool, ∀ i, T.w i x = b := by
  have notall : ¬ G ⊆ [x] := by
    intro all
    have cap := size_of_subset J.conn.nd all
    have lim := J.threshold
    have lo := J.refined.1
    simp only [List.length_singleton] at cap
    omega
  obtain ⟨y,hy,a,ha,fa,b,hb,l⟩ := J.conn.cross [x] (by simp) (by simp [hx])
    (by simp) notall
  have eq := List.mem_singleton.mp hy
  subst y
  by_cases e : x = b
  · subst b
    refine ⟨false,fun i => ?_⟩
    have q := l i
    cases hx : T.w i x <;> cases ha : T.w i a <;> simp [hx,ha,one] at *
  by_cases d : a = b
  · subst b
    refine ⟨true,fun i => ?_⟩
    have q := l i
    cases hx : T.w i x <;> cases ha : T.w i a <;> simp [hx,ha,one] at *
  have A : ArmAt T G (tri x a b) x a b := ⟨hx,ha,hb,fun f => fa (by simp [f]),
     e,d,l,fun _ => Iff.rfl⟩
  have h : tri x a b ∈ arms E x := in_arms.mpr ⟨(P.mem _).mpr A.hits,A.here⟩
  have := List.length_pos_of_mem h
  unfold deg at zero
  omega

theorem bound_positive (nd : V.Nodup) (pos : ∀ v ∈ V, 0 < deg E v)
    (cap : ∀ v ∈ V, deg E v ≤ d) (P : Pool T G E) (off : z ∉ V) :
    ∃ r, 2*tally V (price E) ≤ d*r ∧ r + V.length + deg E z ≤ 3*E.length := by
  let f := fun v => deg E v - 1
  have nz := List.nodup_cons.mpr ⟨off,nd⟩
  have bound := sum_incidence P (List.Subset.refl _) nz
  rw [tally_cons] at bound
  refine ⟨tally V f,?_,?_⟩
  · rw [←tally_scale,←tally_scale]
    apply tally_mono
    intro v h
    have e := Nat.mul_le_mul_right (f v) (cap v h)
    have eq : f v + 1 = deg E v := by have := pos _ h; unfold f;omega
    have cost : 2*price E v = deg E v * f v := by
      have q := bin_eq (deg E v)
      have w := congrArg (fun r => deg E v*r) eq
      unfold price
      grind
    exact cost ▸ e
  have eq : tally V (fun a => f a + 1) ≤ tally V (deg E) :=
    tally_mono fun a h => by have := pos _ h; unfold f; omega
  rw [tally_plus,tally_const,Nat.mul_one] at eq
  omega

theorem Tight.moment (Z : Tight T G k) (J : Giant T U G k) (P : Pool T G E)
    (C : Chief G E k z q) (mx : ∀ v ∈ G, deg E v ≤ deg E z) :
    2*tally G (price E) ≤ 2*price E z + min (deg E z) (q+4) * (q+28) := by
  let V := without G [z]
  let Y := keep V fun v => deg E v = 0
  let W := without V Y
  have nv : V.Nodup := omit_nd _ J.conn.nd
  have ny : Y.Nodup := List.filter_sublist.nodup nv
  have sy : Y ⊆ V := List.filter_sublist.subset
  have idle : Y.length ≤ 2 := by
    apply disjoint_charge Y [false,true] (fun v b => ∀ i, T.w i v = b) ny
    · intro v h
      obtain ⟨b,hb⟩ := isolate_fixed J P (omitted.mp (sy h)).1 (kept.mp h).2
      exact ⟨b,by cases b <;> simp,hb⟩
    exact fun v hv w hw _ e f => P.sep v (omitted.mp (sy hv)).1 w (omitted.mp (sy hw)).1
      (fun i => (e i).trans (f i).symm)
  have zero : tally Y (price E) ≤ tally Y (fun _ => 0) :=
    tally_mono fun v h => by rw [price,(kept.mp h).2]; decide
  rw [tally_const,Nat.mul_zero] at zero
  have pos (v) (h : v ∈ W) : 0 < deg E v := by
    obtain ⟨inV,notY⟩ := omitted.mp h
    exact Nat.pos_of_ne_zero fun eq => notY (kept.mpr ⟨inV,eq⟩)
  have side (v) (h : v ∈ W) : v ∈ G ∧ v ≠ z := by
    simpa using omitted.mp (omitted.mp h).1
  have cap (v) (h : v ∈ W) : deg E v ≤ min (deg E z) (q+4) :=
    Nat.le_min.mpr ⟨mx _ (side _ h).1,C.second J P (side _ h).1 (side _ h).2⟩
  obtain ⟨r,a,b⟩ := bound_positive (V:=W) (omit_nd Y nv) pos cap P (z:=z)
    (fun h => (side _ h).2 rfl)
  have n1 : 1 + V.length = G.length :=
    omit_len J.conn.nd (V:=[z]) (by simp) (by simp [C.root])
  have n2 : Y.length + W.length = V.length := omit_len nv ny sy
  have scale := (Z.scale J).1
  have be := Z.edges J P
  have eq := C.size
  have fee := Nat.mul_le_mul_left (min (deg E z) (q+4)) (show r ≤ q+28 by omega)
  have tail : tally V (price E) ≤ tally Y (price E) + tally W (price E) :=
    tally_partition nv _
  have main : tally G (price E) ≤ tally [z] (price E) + tally V (price E) :=
    tally_partition J.conn.nd _
  rw [tally_cons,tally_nil] at main
  omega

end Erasure.Star
#print axioms Erasure.Star.Tight.edges
#print axioms Erasure.Star.Tight.moment
