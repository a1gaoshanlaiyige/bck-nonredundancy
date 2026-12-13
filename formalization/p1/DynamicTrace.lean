import MatrixTrace

/-!
# Two finite elimination lemmas for changing row spaces

* For a triangular family, eliminate a coordinate using the last eligible
  row. This never asks a witness to obey a test in its future.
* For a family with private coordinates, split it upon restriction to a
  new support. The lost directions vanish on the new support. Therefore
  a trace estimate need only charge the coordinates actually removed.
-/

namespace P1.Dynamic
open P1.Trace
variable {A I : Type} {t : Nat}

/-- Maximal index in a nonempty finite sublist, among the eligible rows. -/
theorem last (r : List (Fin t)) (p : Fin t → Prop) (h : ∃ i ∈ r, p i) :
    ∃ i ∈ r, p i ∧ ∀ j ∈ r, p j → j ≤ i := by
  induction r with
  | nil => simp at h
  | cons i r ih =>
    by_cases hx : ∃ j ∈ r, p j
    · obtain ⟨j,hj,hp,hm⟩ := ih hx
      by_cases hy : p i ∧ j < i
      · refine ⟨i,by simp,hy.1,?_⟩
        intro k hk he
        rcases List.mem_cons.mp hk with rfl | hk
        · exact Fin.le_refl _
        · have := hm k hk he; omega
      · refine ⟨j,List.mem_cons_of_mem _ hj,hp,?_⟩
        intro k hk he
        rcases List.mem_cons.mp hk with rfl | hk
        · have : ¬j < k := fun e => hy ⟨he,e⟩; omega
        · exact hm k hk he
    · obtain ⟨k,hk,he⟩ := h
      have ke := (List.mem_cons.mp hk).resolve_right (fun e => hx ⟨k,e,he⟩)
      subst k
      refine ⟨i,by simp,he,?_⟩
      intro j hj hy
      have je := (List.mem_cons.mp hj).resolve_right (fun e => hx ⟨j,e,hy⟩)
      subst j
      exact Fin.le_refl _

/-- The row at time i meets its own test and passes all earlier ones. -/
def Tri (pass hit : Fin t → (A → Rat) → Prop)
    (r : List (Fin t)) (V : Fin t → A → Rat) : Prop :=
  ∀ i ∈ r, hit i (V i) ∧ ∀ j ∈ r, j < i → pass j (V i)

theorem clear_tri (pass hit : Fin t → (A → Rat) → Prop)
    (hp : ∀ i, Closed (pass i))
    (hh : ∀ i f g c, hit i f → pass i g → hit i (axpy f g c))
    (r : List (Fin t)) (hn : r.Nodup)
    (V : Fin t → A → Rat) (hv : Tri pass hit r V) (kill : List A) :
    ∃ s : List (Fin t), ∃ U : Fin t → A → Rat, s.Nodup ∧ s ⊆ r ∧
      r.length ≤ s.length + kill.length ∧ Tri pass hit s U ∧
      ∀ i ∈ s, ∀ a ∈ kill, U i a = 0 := by
  induction kill with
  | nil => exact ⟨r,V,hn,fun _ h=>h,by simp,hv,fun _ _ _ h=>by simp at h⟩
  | cons a l ih =>
    obtain ⟨s,F,hs,hsub,hl,hf,hz⟩ := ih
    by_cases h : ∃ j ∈ s, F j a ≠ 0
    · obtain ⟨j,hj,hne,hmax⟩ := last s (fun i => F i a ≠ 0) h
      let u := s.erase j
      have hs' : u ⊆ s := fun _ h => List.mem_of_mem_erase h
      let G := fun i => axpy (F i) (F j) (-(F i a / F j a))
      refine ⟨u,G,hs.erase j,fun _ h => hsub (hs' h),?_,?_,?_⟩
      · unfold u
        rw [List.length_erase_of_mem hj,List.length_cons]
        have := List.length_pos_of_mem hj
        omega
      · intro i hi
        have fi := hf i (hs' hi)
        by_cases he : F i a = 0
        · have eg : G i = F i := by funext x; simp only [G,axpy,he,Rat.div_def,Rat.zero_mul,show -(0:Rat)=0 by decide,Rat.add_zero]
          rw [eg]
          exact ⟨fi.1, fun _ hk => fi.2 _ (hs' hk)⟩
        have hij : i < j := by
          have hij := hmax i (hs' hi) he
          have hne' : i ≠ j := fun e => hs.not_mem_erase (e ▸ hi)
          omega
        have fj := hf j hj
        refine ⟨hh i _ _ _ fi.1 (fj.2 _ (hs' hi) hij),?_⟩
        intro k hk hki
        exact (hp k).2 _ _ _ (fi.2 _ (hs' hk) hki) (fj.2 _ (hs' hk) (by omega))
      · intro i hi b hb
        rcases List.mem_cons.mp hb with he | he
        · subst b
          change F i a + -(F i a / F j a) * F j a = 0
          rw [Rat.neg_mul, Rat.div_mul_cancel hne, Rat.add_neg_cancel]
        · simp only [G,axpy,hz i (hs' hi) b he,hz j hj b he,Rat.mul_zero,Rat.add_zero]
    · refine ⟨s,F,hs,hsub,by rw [List.length_cons];omega,hf,?_⟩
      intro i hi z hz'
      rcases List.mem_cons.mp hz' with he | he
      · subst z; exact Classical.byContradiction fun e => h ⟨i,hi,e⟩
      · exact hz i hi z he

variable {W : (A → Rat) → Prop} {S T : A → Prop} {r : List I}

/-- Rows inside W with private coordinates in S. -/
def Frame (W : (A → Rat) → Prop) (S : A → Prop) (r : List I) : Prop :=
  ∃ V : I → A → Rat, ∃ p : I → A,
    Minor r V p ∧ ∀ i ∈ r, W (V i) ∧ S (p i)

theorem Frame.relax {W' : (A → Rat) → Prop} (h : Frame W S r)
    (hw : ∀ f, W f → W' f) (hs : ∀ x, S x → T x) : Frame W' T r := by
  obtain ⟨V,p,hp,hv⟩ := h
  exact ⟨V,p,hp,fun i hi=>⟨hw _ (hv i hi).1,hs _ (hv i hi).2⟩⟩

def Without (W : (A → Rat) → Prop) (z : A) := fun f => W f ∧ f z = 0

theorem closed_without (hw : Closed W) (z : A) : Closed (Without W z) := by
  refine ⟨⟨hw.1,rfl⟩,?_⟩
  rintro f g k ⟨hf,hf'⟩ ⟨hg,hg'⟩
  exact ⟨hw.2 _ _ _ hf hg,by simp only [axpy,hf',hg',Rat.mul_zero,Rat.add_zero]⟩

private theorem adjust (hw : Closed W) (z : A) (r : List I) (V : I → A → Rat)
    (p : I → A) (hv : ∀ i ∈ r, Without W z (V i)) (hm : Minor r V p)
    (f : A → Rat) (hf : W f) (hz : f z = 1) :
    ∃ g, W g ∧ g z = 1 ∧ ∀ i ∈ r, g (p i) = 0 := by
  induction r with
  | nil => exact ⟨f,hf,hz,by simp⟩
  | cons i r ih =>
    have hi : i ∈ i::r := by simp
    have h : r ⊆ i::r := fun _ h => List.mem_cons_of_mem _ h
    obtain ⟨g,hg,hz',hc⟩ := ih (fun _ h' => hv _ (h h'))
      ⟨fun _ h' => hm.1 _ (h h'),fun _ h' _ h'' => hm.2 _ (h h') _ (h h'')⟩
    refine ⟨axpy g (V i) (-(g (p i))),hw.2 _ _ _ hg (hv i hi).1,?_,?_⟩
    · simp only [axpy,hz',(hv i hi).2,Rat.mul_zero,Rat.add_zero]
    · intro j hj
      by_cases he : i=j
      · subst j; simp only [axpy,hm.1 i hi,Rat.mul_one,Rat.add_neg_cancel]
      · have hj' := (List.mem_cons.mp hj).resolve_left (Ne.symm he)
        simp only [axpy,hc _ hj',hm.2 i hi j hj he,Rat.mul_zero,Rat.add_zero]

theorem Frame.add [DecidableEq I] {z : A} {i : I}
    (h : Frame (Without W z) S r) (hw : Closed W)
    (hz : S z) (w : A → Rat) (hv : W w) (he : w z ≠ 0) :
    Frame W S (i::r) := by
  obtain ⟨V,p,hm,hr⟩ := h
  let f := axpy (fun _ => 0) w (1 / w z)
  have hf : W f := hw.2 _ _ _ hw.1 hv
  have hz' : f z = 1 := by simp only [f,axpy,Rat.zero_add,Rat.div_mul_cancel he]
  obtain ⟨g,hg,hz'',hc⟩ := adjust hw z r V p (fun _ h => (hr _ h).1) hm f hf hz'
  refine ⟨fun j => if j=i then g else V j,fun j => if j=i then z else p j,⟨?_,?_⟩,?_⟩
  · intro j hj
    by_cases e : j=i
    · simp only [e,if_true,hz'']
    · simp only [e,if_false,hm.1 j ((List.mem_cons.mp hj).resolve_left e)]
  · intro j hj k hk hne
    by_cases e : j=i
    · subst j
      have hk' := (List.mem_cons.mp hk).resolve_left (Ne.symm hne)
      simp only [if_true,Ne.symm hne,if_false,hc k hk']
    · have hj' := (List.mem_cons.mp hj).resolve_left e
      by_cases e' : k=i
      · subst k
        simp only [e,if_false,if_true,(hr j hj').1.2]
      · have hk' := (List.mem_cons.mp hk).resolve_left e'
        simp only [e,e',if_false,hm.2 j hj' k hk' hne]
  · intro j hj
    by_cases e : j=i
    · subst j; simp only [if_true]; exact ⟨hg,hz⟩
    · have hj' := (List.mem_cons.mp hj).resolve_left e
      simp only [e,if_false]
      exact ⟨(hr j hj').1.1,(hr j hj').2⟩

def Kernel (W : (A → Rat) → Prop) (T : A → Prop) :=
  fun f => W f ∧ ∀ a, T a → f a = 0

theorem closed_kernel (hw : Closed W) (T : A → Prop) : Closed (Kernel W T) := by
  refine ⟨⟨hw.1,fun _ _ => rfl⟩,?_⟩
  rintro f g c ⟨hf,hf'⟩ ⟨hg,hg'⟩
  exact ⟨hw.2 _ _ _ hf hg,fun a h => by
    simp only [axpy,hf' a h,hg' a h,Rat.mul_zero,Rat.add_zero]⟩

/-- Split according to restriction to T. The second family is supported
    off T, without losing any direction in the count. -/
theorem split [DecidableEq I] {W : (A → Rat) → Prop} (hw : Closed W) (S T : A → Prop)
    (r : List I) (hn : r.Nodup) (h : Frame W S r) :
    ∃ a b : List I, a.Nodup ∧ b.Nodup ∧ a ⊆ r ∧
      r.length = a.length + b.length ∧ Frame W T a ∧
      Frame (Kernel W T) (fun x => S x ∧ ¬T x) b := by
  obtain ⟨V,p,hm,hv⟩ := h
  by_cases he : ∃ i ∈ r, ∃ z, T z ∧ V i z ≠ 0
  · obtain ⟨i,hi,z,hz,hne⟩ := he
    let l := r.erase i
    have hl : l ⊆ r := fun _ h => List.mem_of_mem_erase h
    have hx : ∀ j ∈ l, i ≠ j := by
      intro j hj e
      subst j
      exact hn.not_mem_erase hj
    let U := fun j => axpy (V j) (V i) (-(V j z / V i z))
    have uf : Frame (Without W z) S l := by
      refine ⟨U,p,⟨?_,?_⟩,?_⟩
      · intro j hj
        simp only [U,axpy,hm.1 j (hl hj),hm.2 i hi j (hl hj) (hx j hj),
          Rat.mul_zero,Rat.add_zero]
      · intro j hj k hk hk'
        simp only [U,axpy,hm.2 j (hl hj) k (hl hk) hk',hm.2 i hi k (hl hk) (hx k hk),
          Rat.mul_zero,Rat.add_zero]
      · intro j hj
        refine ⟨⟨hw.2 _ _ _ (hv j (hl hj)).1 (hv i hi).1,?_⟩,(hv j (hl hj)).2⟩
        simp only [U,axpy,Rat.neg_mul,Rat.div_mul_cancel hne,Rat.add_neg_cancel]
    obtain ⟨a,b,ha,hb,hs,hm',hu,hb'⟩ := split (closed_without hw z) S T l (hn.erase _) uf
    have hh : i ∉ a := fun h => hn.not_mem_erase (hs h)
    refine ⟨i::a,b,List.nodup_cons.mpr ⟨hh,ha⟩,hb,?_,?_,
      hu.add hw hz (V i) (hv i hi).1 hne,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with e | hj
      · exact e.symm ▸ hi
      · exact hl (hs hj)
    · unfold l at hm'
      rw [List.length_erase_of_mem hi] at hm'
      have := List.length_pos_of_mem hi
      rw [List.length_cons]
      omega
    · exact hb'.relax (fun _ h => ⟨h.1.1,h.2⟩) (fun _ e => e)
  · have hz : ∀ i ∈ r, ∀ z, T z → V i z = 0 :=
      fun i hi a ha => Classical.byContradiction fun hn => he ⟨i,hi,a,ha,hn⟩
    refine ⟨[],r,by simp,hn,by simp,by simp,⟨V,p,by simp [Minor],by simp⟩,V,p,hm,?_⟩
    intro i hi
    refine ⟨⟨(hv i hi).1,hz i hi⟩,(hv i hi).2,?_⟩
    intro e
    have h₁ := hz i hi _ e
    rw [hm.1 _ hi] at h₁
    contradiction
termination_by r.length
decreasing_by
  rw [List.length_erase_of_mem hi]
  have := List.length_pos_of_mem hi
  omega

section
open Classical

private theorem kernel_dot (l l' : List A) (f : A → Rat)
    (h : ∀ a ∈ l', f a = 0) :
    dot l f f = dot (l.filter (fun a => !decide (a ∈ l'))) f f := by
  unfold dot
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases he : a ∈ l'
    · simp only [List.filter_cons, he,decide_true,Bool.not_true,Bool.false_eq_true,
        if_false,sum,h a he,Rat.zero_mul,Rat.zero_add,ih]
    · simp only [List.filter_cons, he,decide_false,Bool.not_false,if_true,sum,ih]

/-- Only rows lost upon restriction have to be charged. The trace
    estimate uses exactly the old coordinates not in the smaller list.
    The additive form makes the budget telescope. -/
theorem Frame.restrict (hw : Closed W)
    (l l' : List A) (hl : l'.Sublist l) (hn : r.Nodup)
    (h : Frame W (fun a=>a ∈ l) r) (K C : Nat)
    (bound : ∀ f, W f → ∀ a ∈ l, (K : Rat) * (f a * f a) ≤ C * dot l f f) :
    ∃ s : List I, s.Nodup ∧ s ⊆ r ∧ Frame W (fun a=>a ∈ l') s ∧
      K*r.length + l'.length*C ≤ K*s.length + l.length*C := by
  let T := fun a => a ∈ l'
  let p := fun a => decide (T a)
  let u := l.filter (fun a => !p a)
  obtain ⟨s,b,hs,hb,hsub,he,hf,V,q,hq,hv⟩ :=
    split hw _ T r hn h
  have hc : K*b.length ≤ u.length*C := by
    apply leverage (closed_kernel hw T) q u b hb V (fun _ he => (hv _ he).1) hq
    · intro i hi
      have hh := (hv i hi).2
      exact List.mem_filter.mpr ⟨hh.1,by simp only [p,hh.2,decide_false,Bool.not_false]⟩
    · intro f h a ha
      have hu : u ⊆ l := List.filter_sublist.subset
      have hh := bound f h.1 a (hu ha)
      rw [kernel_dot l l' f h.2] at hh
      exact hh
  have hlen : l'.length + u.length ≤ l.length := by
    have he' : l'.filter p = l' :=
      List.filter_eq_self.mpr fun a ha => decide_eq_true ha
    have h₁ := (hl.filter p).length_le
    rw [he'] at h₁
    have h₂ : (l.filter p).length + u.length = l.length := by
      rw [←List.length_append]
      exact (List.filter_append_perm p l).length_eq
    omega
  have hh := Nat.mul_le_mul_right C hlen
  rw [Nat.add_mul] at hh
  refine ⟨s,hs,hsub,hf,?_⟩
  rw [he,Nat.mul_add]
  omega

end

theorem cart_sublist {B : Type} {l l' : List A} {q q' : List B}
    (hl : l'.Sublist l) (hq : q'.Sublist q) :
    (cart l' q').Sublist (cart l q) := by
  induction hl with
  | slnil => exact List.Sublist.refl _
  | cons x _ ih => exact (List.nil_sublist _).append ih
  | cons₂ x _ ih => exact (hq.map (fun y => (x,y))).append ih

end P1.Dynamic
