import StarUnion

/-!
# A fork forest plus at most five exceptional labels

Prefer a one-vertex extension whenever any true triple allows one.
Otherwise a crossing triple brings in two vertices. No other ordinary
edge can close on that step: it would either give a one-vertex
extension already, or share both new vertices with the fork.
-/

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

variable {B H : List (Fin n)}

def Inside (V : List (Fin n)) (e : Edge n) := ∀ v, e v → v ∈ V

structure Forks (T : Table n t m) (G : List (Fin n)) (z : Fin n)
    (V D B H : List (Fin n)) (L : List (Edge n)) : Prop where
  ex : Exposure T G V D
  root : z ∈ V
  free : z ∉ B
  nd : B.Nodup
  marked : B ⊆ V
  balance : B.length + 2*D.length = V.length+1
  count : H.length = L.length
  size : 2*L.length + 1 ≤ V.length
  internal : ∀ e ∈ L, Inside V e
  parent : ∀ v, deg L v ≤ H.count v + 1
  paid : ∀ e, Ordinary T G e → Inside V e → e ∈ L ∨ ∃ b ∈ B, e b

theorem Forks.start (T : Table n t m) (hz : z ∈ G) :
    Forks T G z [z] [z] [] [] [] := by
  refine ⟨⟨by simp,by simp [hz],by simp,List.Subset.refl _,fun _ _ h => h⟩,
    by simp,by simp,by simp,by simp,rfl,rfl,by simp,by simp,fun _ => by
    simp [deg,arms,keep],?_⟩
  rintro e ⟨x,a,b,q⟩ seen
  have f := List.mem_singleton.mp (seen _ q.here)
  have g := List.mem_singleton.mp (seen _ q.rotate.here)
  exact False.elim (q.xa (f.trans g.symm))

def Saving (T : Table n t m) (G V : List (Fin n)) :=
  ∃ x ∈ V, ∃ a ∈ G, a ∉ V ∧ ∃ b ∈ a::V, Triple T x a b

namespace Forks
variable (R : Forks T G z V D B H L)

theorem single (hx : x ∈ V) (ha : a ∈ G) (out : a ∉ V) (hb : b ∈ a::V)
    (line : Triple T x a b) (R : Forks T G z V D B H L) :
    Forks T G z (a::V) D (a::B) H L := by
  have fresh : a ∉ B := fun h => out (R.marked h)
  have old : V ⊆ a::V := List.subset_cons_of_subset _ (List.Subset.refl V)
  refine ⟨⟨List.nodup_cons.mpr ⟨out,R.ex.nd⟩,fun _ h => (List.mem_cons.mp h).elim
    (fun e => e.symm ▸ ha) (fun e => R.ex.sub e),by simp,
    fun _ h => old (R.ex.inside h),?_⟩,old R.root,
    fun h => (List.mem_cons.mp h).elim (fun e => out (e ▸ R.root)) R.free,
    List.nodup_cons.mpr ⟨fresh,R.nd⟩,fun _ h => List.mem_cons.mpr
      ((List.mem_cons.mp h).imp_right (fun v => R.marked v)),
    by rw [List.length_cons,List.length_cons]; have := R.balance; omega,
    R.count,by rw [List.length_cons]; have := R.size; omega,
    fun _ h _ v => old (R.internal _ h _ v),R.parent,?_⟩
  · intro f hf he y hy
    have vz := R.ex.chart _ hf he
    rcases List.mem_cons.mp hy with rfl|h
    · have q := hf.sum line
      have fx := vz _ hx
      rcases List.mem_cons.mp hb with eq|g
      · rw [eq] at q; grind
      have := vz _ g
      grind
    exact vz _ h
  intro e g h
  by_cases q : e a
  · exact .inr ⟨a,List.mem_cons_self,q⟩
  have hv : Inside V e := fun y hy => (List.mem_cons.mp (h _ hy)).resolve_left
    (fun eq => q (eq ▸ hy))
  exact (R.paid _ g hv).imp_right (by rintro ⟨b,hb,eb⟩; exact ⟨b,List.mem_cons_of_mem _ hb,eb⟩)

theorem degree_zero (R : Forks T G z V D B H L) (ha : a ∉ V) : deg L a = 0 := by
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  exact ha (R.internal _ (in_arms.mp he).1 _ (in_arms.mp he).2)

theorem fresh_only (no : ¬Saving T G V) (g : Ordinary T G e) (h : Inside (b::a::V) e)
    (ha : a ∉ V) (ea : e a) (eb : ¬e b) : False := by
  obtain ⟨u,v,q⟩ := g.at_vertex ea
  have proven (w) (hw : e w) (ne : a ≠ w) : w ∈ V := by
    have seen := h _ hw
    simp only [List.mem_cons] at seen
    exact (seen.resolve_left (fun t => eb (t ▸ hw))).resolve_left (Ne.symm ne)
  exact no ⟨u,proven _ q.rotate.here q.xa,a,q.hx,ha,v,
    List.mem_cons_of_mem _ (proven _ q.rotate.rotate.here q.xb),q.line.rotate.flip⟩

theorem close (no : ¬Saving T G V) (sep : Separated T G)
    (A : ArmAt T G e x a b) (g : Ordinary T G f) (h : Inside (b::a::V) f)
    (fa : a ∉ V) (fb : b ∉ V) : f = e ∨ Inside V f := by
  by_cases ha : f a
  · by_cases hb : f b
    · exact .inl (sep.unique g A.hits ha hb A.rotate.here A.rotate.rotate.here A.ab)
    exact False.elim (fresh_only no g h fa ha hb)
  by_cases hb : f b
  · have g' : Inside (a::b::V) f := fun v hv => by
      have := h _ hv
      simp only [List.mem_cons] at *
      grind
    exact False.elim (fresh_only no g g' fb hb ha)
  exact .inr fun v hv => ((List.mem_cons.mp (h _ hv)).resolve_left
    (fun t => hb (t ▸ hv)) |> List.mem_cons.mp).resolve_left (fun t => ha (t ▸ hv))

theorem branch_parent (R : Forks T G z V D B H L) (fa : a ∉ V) (fb : b ∉ V) (v : Fin n) :
    deg (tri x a b::L) v ≤ (x::H).count v + 1 := by
  have p := R.parent v
  rw [List.count_cons]
  by_cases q : tri x a b v
  · have e : deg (tri x a b::L) v = deg L v + 1 := by
      simp [deg,arms,keep,List.filter,q]
    rw [e]
    rcases q with rfl|rfl|rfl
    · simp; omega
    · rw [R.degree_zero fa]; omega
    rw [R.degree_zero fb]; omega
  have e : deg (tri x a b::L) v = deg L v := by simp [deg,arms,keep,List.filter,q]
  rw [e]
  omega

theorem fork (R : Forks T G z V D B H L) (no : ¬Saving T G V) (sep : Separated T G)
    (hx : x ∈ V) (ha : a ∈ G) (fa : a ∉ V) (hb : b ∈ G) (l : Triple T x a b) :
    Forks T G z (b::a::V) (a::D) B (x::H) (tri x a b::L) := by
  have fresh : b ∉ a::V := fun g => no ⟨x,hx,a,ha,fa,b,g,l⟩
  have fb : b ∉ V := fun g => fresh (List.mem_cons_of_mem _ g)
  have A : ArmAt T G (tri x a b) x a b := ⟨R.ex.sub hx,ha,hb,
    fun h => fa (h ▸ hx),fun h => fb (h ▸ hx),
    fun h => fresh (List.mem_cons.mpr (.inl h.symm)),l,fun _ => Iff.rfl⟩
  have g := R.ex.add ha fa
  have old : V ⊆ b::a::V :=
    List.subset_cons_of_subset _ (List.subset_cons_of_subset _ (List.Subset.refl V))
  refine ⟨⟨List.nodup_cons.mpr ⟨fresh,g.nd⟩,
    fun _ h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ hb) (fun e => g.sub e),by simp,
    fun _ h => List.mem_cons_of_mem _ (g.inside h),?_⟩,
    old R.root,R.free,R.nd,fun _ h => old (R.marked h),
    by simp only [List.length_cons]; have := R.balance; omega,
    by simp [R.count],by simp only [List.length_cons]; have := R.size; omega,
    ?_,R.branch_parent fa fb,?_⟩
  · intro f hf he v hv
    have prev := g.chart _ hf he
    rcases List.mem_cons.mp hv with rfl|h
    · have q := hf.sum l
      have fx := prev x (List.mem_cons_of_mem _ hx)
      have ff := prev a List.mem_cons_self
      grind
    exact prev _ h
  · intro e he v hv
    rcases List.mem_cons.mp he with rfl|p
    · rcases hv with rfl|rfl|rfl
      · exact old hx
      · simp
      simp
    exact old (R.internal _ p _ hv)
  intro f q seen
  rcases close no sep A q seen fa fb with eq|into
  · exact .inl (List.mem_cons.mpr (.inl eq))
  exact (R.paid f q into).imp_left (fun h => List.mem_cons_of_mem _ h)

end Forks

structure ForestBound (E : List (Edge n)) (G : List (Fin n)) (z : Fin n) (k : Nat)
    (B H : List (Fin n)) (L : List (Edge n)) : Prop where
  nd : B.Nodup
  sub : B ⊆ G
  nz : z ∉ B
  tiny : B.length ≤ 5
  count : H.length = L.length
  limit : L.length ≤ k
  parent : ∀ v, deg L v ≤ H.count v + 1
  paid : ∀ e ∈ E, e ∈ L ∨ ∃ b ∈ B, e b

theorem Giant.grow (J : Giant T U G k) (P : Pool T G E)
    {V D B H : List (Fin n)} {L : List (Edge n)} (R : Forks T G z V D B H L) :
    ∃ B H L, ForestBound E G z k B H L := by
  by_cases done : G ⊆ V
  · have cap := J.local_cost R.ex.nd R.ex.sub R.ex.pos R.ex.inside R.ex.chart
    have size := J.size
    have bound := size_of_subset R.ex.nd R.ex.sub
    have fl := R.size
    have eq := R.balance
    exact ⟨B,H,L,R.nd,fun _ hb => R.ex.sub (R.marked hb),R.free,by omega,
      R.count,by omega,R.parent,fun e he => R.paid e ((P.mem _).mp he)
        (fun _ h => done (((P.mem _).mp he).in_G h))⟩
  have short := strict_sub R.ex.nd R.ex.sub done
  by_cases save : Saving T G V
  · obtain ⟨x,hx,a,ha,fa,b,hb,l⟩ := save
    exact J.grow P (R.single hx ha fa hb l)
  obtain ⟨x,hx,a,ha,fa,b,hb,l⟩ := J.conn.cross _ R.ex.nd R.ex.sub R.ex.pos done
  exact J.grow P (R.fork save P.sep hx ha fa hb l)
termination_by G.length - V.length
decreasing_by all_goals simp only [List.length_cons] <;> omega

theorem Giant.forest (J : Giant T U G k) (P : Pool T G E) (hz : z ∈ G) :
    ∃ B H L, ForestBound E G z k B H L :=
  J.grow P (Forks.start T hz)

end Erasure.Star

#print axioms Erasure.Star.Giant.forest
