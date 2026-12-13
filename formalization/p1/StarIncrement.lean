import StarRotate

/-!
# Connected quadratic budget from incremental charts

For a component of tangent rank r the moment cost, apart from the
single common constant, is at most binom(r,2)+1 plus the degree of
its identically false column, if any. Crossing an ordinary line through
that exceptional vertex can spend its extra credit only once.
-/

namespace Erasure.Star
open P1.Spread Latin Forest

variable {n t k d : Nat} {m : Fin t → Mode} {T : Table n t m}
  {s : List (Fin t)} {U G V D : List (Fin n)} {x y z w a b : Fin n}
  {e f : Edge n} {E L : List (Edge n)}

variable {X F W B : List (Fin n)} {i : Fin t} {q : Nat}

variable {r : List (Fin t)}


open P1.Trace

theorem fixed_tangent (T : Table n t m) {b : Bool}
    (v : ∀ i, T.w i x = b) {f} (hf : Space T s f) : f x = 0 :=
  hf (fun g => g x) (bit b) (by intro f g c; rfl) (fun i _ => by simp only [row,v])

theorem open_silent (l : Triple T x a b) (h : ¬OpenAt T (List.finRange t) [] x)
    (p : OpenAt T (List.finRange t) V a) : Silent T x := by
  obtain ⟨f,hf,_,ne⟩ := p
  intro i
  by_cases hi : T.w i x = false
  · exact hi
  have hx (j) : T.w j x = true := by
    cases hj : T.w j x
    · apply False.elim
      apply h
      refine ⟨_,Space.diff (List.mem_finRange i) (List.mem_finRange j) T,
        by simp [Forest.Zero],?_⟩
      simp [axpy,row,bit,hj,Rat.add_zero]; grind
    rfl
  apply False.elim
  apply ne
  apply fixed_tangent (b:=false) T _ hf
  intro j
  have k := l j
  rw [hx j] at k
  cases ha : T.w j a <;> cases hb : T.w j b <;> simp [ha,hb,one] at *

/-- Unspent credits only have to cover edges whose other two endpoints
    are both still absent. -/
def Unused (T : Table n t m) (G : List (Fin n)) (E L : List (Edge n)) (V : List (Fin n)) :=
  ∀ x ∈ G, Silent T x → ∀ e ∈ arms E x, (∀ y, e y → y ∈ V → y = x) → e ∈ L

theorem Unused.next (u : Unused T G E L V) (a : Fin n) :
    Unused T G E L (a::V) :=
  fun _ hx sil e he free => u _ hx sil e he (fun _ h h' => free _ h (List.mem_cons_of_mem _ h'))

theorem Unused.spend (P : Pool T G E) (u : Unused T G E L V)
    (hx : x ∈ V) (gx : x ∈ G) (ha : a ∈ G) (out : a ∉ V) (hb : b ∈ G)
    (l : Triple T x a b) (p : OpenAt T s V a) (sil : Silent T x) :
    ∃ L', L'.length + 1 = L.length ∧ Unused T G E L' (a::V) := by
  classical
  obtain ⟨f,hf,zero,ne⟩ := p
  have sum := hf.sum l
  have val := zero x hx
  have fb : b ∉ V := by
    intro h
    have e := zero b h
    grind
  have ab : a ≠ b := by intro e; subst b; grind
  have edge : ArmAt T G (tri x a b) x a b :=
    ⟨gx,ha,hb,by grind,by grind,ab,l,fun _ => Iff.rfl⟩
  have mem : tri x a b ∈ L := u x gx sil _
    (in_arms.mpr ⟨(P.mem _).mpr edge.hits, edge.here⟩)
    (by intro y hy hv; unfold tri at hy; grind)
  refine ⟨L.erase (tri x a b),?_,?_⟩
  · rw [List.length_erase_of_mem mem]
    have := List.length_pos_of_mem mem
    omega
  intro z hz sz e he free
  have distinct : e ≠ tri x a b := by
    intro eq
    subst e
    have q := free x edge.here (List.mem_cons_of_mem _ hx)
    have r := free a edge.rotate.here List.mem_cons_self
    exact edge.xa (q.trans r.symm)
  exact (List.mem_erase_of_ne distinct).mpr (u.next _ z hz sz e he free)

theorem account (P : Pool T G E) (cc : Connected T G)
    {V F D : List (Fin n)} {L : List (Edge n)} {d : Nat}
    (nd : V.Nodup) (sub : V ⊆ G) (pos : 0 < V.length)
    (u : Unused T G E L V)
    (chart : ChartOn T (List.finRange t) V D)
    (rem : ChartOn T (List.finRange t) G (V ++ F))
    (paid : Form.Block T (List.finRange t) V d)
    (bound : d + L.length ≤ Anchor.bin D.length + 1 + q)
    (left : D.length + F.length ≤ k) :
    Form.Block T (List.finRange t) G (Anchor.bin k + 1 + q) := by
  by_cases done : G ⊆ V
  · obtain ⟨K,hK,ok⟩ := paid.relax (d':=Anchor.bin k+1+q)
      (by have := Anchor.bin_mono (show D.length ≤ k by omega); omega)
    exact ⟨K,hK,fun _ f e z _ a _ b => ok _ f e z _ (done a) _ (done b)⟩
  have short := strict_sub nd sub done
  obtain ⟨x,hx,a,ha,fa,b,hb,l⟩ := cc.cross _ nd sub pos done
  have step := List.nodup_cons.mpr ⟨fa,nd⟩
  have incl : a::V ⊆ G := by simp [ha,sub]
  have npos : 0 < (a::V).length := by simp
  by_cases p : OpenAt T (List.finRange t) V a
  · obtain ⟨j,hj,drop⟩ := rotate_chart (D:=F) T (List.finRange t) p
      (fun f hf hz zero => rem _ hf (fun v hv => (List.mem_append.mp hv).elim
        (hz v) (zero v)) a ha)
    have nr : ChartOn T (List.finRange t) G ((a::V) ++ F.erase j) := by
      intro f hf z
      have v : Zero V f := fun y hy => z _ (by simp; grind)
      have g := drop _ hf v (z a (by simp)) (fun y hy => z _ (by simp; grind))
      exact rem _ hf (fun y hy => (List.mem_append.mp hy).elim (v y) (g y))
    have nc : ChartOn T (List.finRange t) (a::V) (a::D) := by
      intro f hf z y hy
      rcases List.mem_cons.mp hy with rfl|h
      · exact z _ List.mem_cons_self
      exact chart _ hf (fun _ hh => z _ (List.mem_cons_of_mem _ hh)) _ h
    have nleft : (a::D).length + (F.erase j).length ≤ k := by
      rw [List.length_cons,List.length_erase_of_mem hj]
      have := List.length_pos_of_mem hj
      omega
    have bin : Anchor.bin (a::D).length = Anchor.bin D.length+D.length := by
      simp only [List.length_cons,Anchor.bin_add,show Anchor.bin 1=0 by decide,Nat.mul_one,Nat.add_zero]
    by_cases wide : OpenAt T (List.finRange t) [] x
    · exact account P cc step incl npos (u.next _) nc nr (paid.save chart hx wide l)
        (by omega) nleft
    obtain ⟨L',loss,pay⟩ := u.spend P hx (sub hx) ha fa hb l p (open_silent l wide p)
    exact account P cc step incl npos pay nc nr (paid.next chart) (by omega) nleft
  have nc : ChartOn T (List.finRange t) (a::V) D := by
    intro f hf z y hy
    have v := chart _ hf z
    rcases List.mem_cons.mp hy with rfl|h
    · exact Classical.byContradiction fun h => p ⟨_,hf,v,h⟩
    exact v _ h
  have nr : ChartOn T (List.finRange t) G ((a::V) ++ F) :=
    fun _ hf z => rem _ hf (fun _ hv => z _ (List.mem_cons_of_mem _ hv))
  exact account P cc step incl npos (u.next _) nc nr (paid.forced p) bound left
termination_by G.length - V.length
decreasing_by all_goals simp only [List.length_cons] <;> omega

theorem begin_account (P : Pool T G E) (cc : Connected T G)
    (hx : x ∈ G) (u : Unused T G E L [x])
    (chart : ChartOn T (List.finRange t) G D) :
    Form.Cost T (List.finRange t) U G (Anchor.bin D.length+1+L.length) := by
  have h := Form.Block.one T (List.finRange t) x
  have sub : [x] ⊆ G := by simp [hx]
  by_cases p : OpenAt T (List.finRange t) [] x
  · obtain ⟨j,hj,drop⟩ := rotate_chart (D:=D) T _ p (fun _ f _ z => chart _ f z x hx)
    have rem : ChartOn T (List.finRange t) G ([x] ++ D.erase j) := by
      intro f hf hz
      exact chart _ hf (drop _ hf (by simp [Forest.Zero]) (hz _ (by simp))
        (fun w hw => hz _ (by simp; grind)))
    exact (account P cc (by simp) sub (by simp) u (D:=[x]) (fun _ _ z => z)
      rem h (by simp) (by
        rw [List.length_erase_of_mem hj]
        have := List.length_pos_of_mem hj
        simp only [List.length_singleton]
        omega)).cost _
  have c : ChartOn T (List.finRange t) [x] [] := by
    intro f hf hz y hy
    have := List.mem_singleton.mp hy
    subst y
    exact Classical.byContradiction fun h => p ⟨_,hf,hz,h⟩
  have rem : ChartOn T (List.finRange t) G ([x] ++ D) :=
    fun _ hf hz => chart _ hf (fun _ hv => hz _ (List.mem_cons_of_mem _ hv))
  exact (account P cc (by simp) sub (by simp) u c rem h (by simp) (by simp)).cost _

def Tight (T : Table n t m) (G : List (Fin n)) (k : Nat) : Prop :=
  ∀ D, ChartOn T (List.finRange t) G D → k ≤ D.length

theorem Giant.tight (J : Giant T U G k) (P : Pool T G E)
    (strong : Anchor.bin k < t) (small : ∀ w ∈ G, deg E w + 6 ≤ k) :
    Tight T G k := by
  intro D chart
  apply Classical.byContradiction
  intro fail
  have hk := J.threshold
  have lim := Anchor.bin_mono (show D.length ≤ k-1 by omega)
  have be := Anchor.bin_add (k-1) 1
  rw [show k-1+1=k by omega,show Anchor.bin 1 = 0 by decide,Nat.mul_one] at be
  have sh : Shut T U U := fun _ _ _ h _ _ _ => h
  have aux := sh.minus J.shut (List.Subset.refl U)
  have nd := P1.Ordered.indices t
  by_cases test : ∃ w ∈ G, Silent T w
  · obtain ⟨w,hw,sil⟩ := test
    have u : Unused T G E (arms E w) [w] := by
      intro x hx s e he _
      have := P.sep x hx w hw (fun i => (s i).trans (sil i).symm)
      subst x
      exact he
    have work := begin_account (U:=U) P J.conn hw u chart
    have c : ChartOn T (List.finRange t) [w] [] := by
      intro f hf _ y hy
      have := List.mem_singleton.mp hy
      subst y
      exact fixed_tangent T sil hf
    obtain ⟨A,sub,ok,cost⟩ := J.conn.extend (by simp) (by simp [hw]) (by simp) (by simp) c
    have lower := J.rank nd (by simp) ok sub
    have len := omit_len J.reps.nd J.conn.nd J.sub
    have ub := J.left
    have rem : (without U G).length ≤ 3 := by simp only [List.length_nil,List.length_singleton] at cost; omega
    obtain ⟨d,b,p⟩ := aux.local_cost (p:=3) (List.finRange t)
      (omit_sub _ _) (omit_nd _ J.reps.nd)
      (fun _ sub _ c => Nat.le_trans (size_of_subset c.nd sub) rem)
    have upper := Form.Cost.bound J.reps (work.join b (omit_cover U G) J.shut) nd
    rw [List.length_finRange] at upper
    have bd := small w hw
    unfold deg at bd
    omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos J.conn.pos
  have u : Unused T G E [] [x] := fun _ h g => False.elim (test ⟨_,h,g⟩)
  have work := begin_account (U:=U) P J.conn hx u chart
  have rem := J.refined.2
  obtain ⟨d,b,p⟩ := aux.local_cost (p:=5) (List.finRange t)
    (omit_sub _ _) (omit_nd _ J.reps.nd)
    (fun _ sub _ c => Nat.le_trans (size_of_subset c.nd sub) rem)
  have upper := Form.Cost.bound J.reps (work.join b (omit_cover U G) J.shut) nd
  rw [List.length_finRange,List.length_nil] at upper
  omega

theorem Tight.short (h : Tight T G k) (J : Giant T U G k) (g : Exposure T G V D) :
    V.length ≤ 2*D.length + 2 := by
  obtain ⟨L,_,chart,cost⟩ := J.conn.extend g.nd g.sub g.pos g.inside g.chart
  have := h _ chart
  have sz := J.size
  omega

theorem Tight.scale (h : Tight T G k) (J : Giant T U G k) :
    2*k ≤ G.length+1 ∧ (without U G).length ≤ 3 := by
  obtain ⟨D,_,c,b⟩ := J.conn.chart (List.finRange t)
  have := h _ c
  have len := omit_len J.reps.nd J.conn.nd J.sub
  have ub := J.left
  omega

end Erasure.Star

#print axioms Erasure.Star.Giant.tight
#print axioms Erasure.Star.Tight.short
