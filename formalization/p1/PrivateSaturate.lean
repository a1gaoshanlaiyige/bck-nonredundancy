import PrivateBoard

/-!
# Saturation of the eight joint states

Code a seven-label board by the common centre, the two tips and
the first new label. One low state is ruled out by the private pair.
The joint code has at most eight possible values, and to exceed the
linear bound all eight must occur.
-/

namespace Erasure.Star
open Latin P1.Spread
variable {n t : Nat} {m : Fin t → Mode} {T : Table n t m}
    {U V L : List (Fin n)} {i j h k : Fin t} {x y a b z d e : Fin n}

open Board
namespace Thorn
variable {F : Twin T U i} (R : Thorn F) {s : List (Fin t)}

def cols := R.d :: R.e :: F.nodes

theorem subset : R.cols ⊆ U := by
  intro v hv
  simp only [cols,List.mem_cons] at hv
  rcases hv with rfl|rfl|inF
  · exact R.hd
  · exact R.he
  exact F.sub inF

theorem distinct : R.cols.Nodup := by
  exact List.nodup_cons.mpr ⟨by simp [R.ne,R.fd],
    List.nodup_cons.mpr ⟨R.fe,F.nd⟩⟩

abbrev Code := Bool × Bool × Bool × Bool

def labels (Z X : Bool) : List Code :=
  [(true,false,false,false),
   (false,false,false,false),
   (false,false,true,false),
   (false,true,false,false),
   (false,true,true,false)] ++
   (if Z then [(false,false,false,true),(false,false,true,true),(false,true,false,true)]
    else if X then [(false,false,false,true),(false,false,true,true),(true,false,false,true)]
    else [(true,false,false,true),(false,true,false,true)])

def keys := labels (decide (R.v = F.z)) (decide (R.v = F.x))

def code (j : Fin t) : Code := (T.w j F.z,T.w j F.x,T.w j F.y,T.w j R.d)

private theorem allow : ∀ Z X z x a y b d e : Bool,
    one z x a → one z y b → one (if Z then z else if X then x else a) d e →
    (x = true ∧ y = true → d = false) → (z,x,y,d) ∈ labels Z X := by
  unfold one
  decide

theorem name (j : Fin t) : R.code j ∈ R.keys := by
  have eq : (if decide (R.v = F.z) then T.w j F.z
      else if decide (R.v = F.x) then T.w j F.x else T.w j F.a) = T.w j R.v := by
    have side := R.side
    simp
    split <;> grind
  exact allow _ _ _ _ _ _ _ _ _ (F.l j) (F.r j) (by rw [eq]; exact R.l j)
    (fun e => (F.p j).mp e ▸ R.first)

theorem recover (e : R.code j = R.code k) :
    ∀ v ∈ R.cols, T.w j v = T.w k v := by
  simp only [code,Prod.mk.injEq] at e
  have q : F.shape j = F.shape k := by simp [Twin.shape,e.1,e.2.1,e.2.2.1]
  have v : R.v ∈ F.nodes := by
    have side := R.side
    simp [Twin.nodes]
    grind
  have t := R.l.tail (F.shaped q R.v v) e.2.2.2
  intro w hw
  simp only [cols,List.mem_cons] at hw
  rcases hw with rfl|rfl|hw
  · exact e.2.2.2
  · exact t
  exact F.shaped q w hw

theorem size : R.keys.length ≤ 8 := by
  unfold keys labels
  split <;> simp <;> split <;> decide

theorem reduced (u : Reps T U) (hn : n ≤ 8) (ht : 8 ≤ t) (many : n < t) :
    ∃ s, Trimmed T U R.cols s := by
  apply truncate u hn ht many rfl R.distinct R.subset
  intro p
  have sz := disjoint_charge (List.finRange t) R.keys
    (fun j v => R.code j = v) (P1.Ordered.indices t)
    (fun j _ => ⟨_,R.name j,rfl⟩)
    (fun j _ k _ _ a b => p j k (R.recover (a.trans b.symm)))
  rw [List.length_finRange] at sz
  exact Nat.le_trans sz R.size

theorem realizes (c : Trimmed T U R.cols s) (q : Code) (hq : q ∈ R.keys) :
    ∃ j ∈ s, R.code j = q := by
  apply Classical.byContradiction
  intro nope
  have sz := disjoint_charge s (R.keys.erase q) (fun j v => R.code j = v) c.nd
    (fun j hj => ⟨R.code j,(List.mem_erase_of_ne
      (fun e => nope ⟨j,hj,e⟩ : R.code j ≠ q)).mpr (R.name j),rfl⟩)
    (fun j hj k hk _ a b => c.inject j hj k hk (R.recover (a.trans b.symm)))
  rw [List.length_erase_of_mem hq] at sz
  have n := c.large
  have r := R.size
  omega

theorem side_forced (c : Trimmed T U R.cols s) : R.v = F.z ∨ R.v = F.x := by
  apply Classical.byContradiction
  intro no
  have sz := disjoint_charge s R.keys (fun j v => R.code j = v) c.nd
    (fun j _ => ⟨_,R.name j,rfl⟩)
    (fun j hj k hk _ a b => c.inject j hj k hk (R.recover (a.trans b.symm)))
  have n := c.large
  simp only [not_or] at no
  have sm : R.keys.length = 7 := by simp [keys,labels,no.1,no.2]
  omega

theorem four (c : Trimmed T U R.cols s) (y d : Bool) :
    ∃ j ∈ s, R.code j = (false,false,y,d) := by
  apply R.realizes c
  rcases R.side_forced c with h|h <;> cases y <;> cases d <;>
    simp [keys,labels,h] <;> split <;> simp

theorem fourth (c : Trimmed T U R.cols s) :
    ∃ j ∈ s, R.code j = (false,true,false,false) :=
  R.realizes c _ (by simp [keys,labels])

theorem final (c : Trimmed T U R.cols s) :
    (R.v = F.z ∧ ∃ j ∈ s, R.code j = (false,true,false,true)) ∨
    (R.v = F.x ∧ ∃ j ∈ s, R.code j = (true,false,false,true)) := by
  rcases R.side_forced c with h|h
  · exact Or.inl ⟨h,R.realizes c _ (by simp [keys,labels,h])⟩
  have ne : F.x ≠ F.z := by have nd := F.nd; simp at nd; grind
  exact Or.inr ⟨h,R.realizes c _ (by simp [keys,labels,h,ne])⟩

end Thorn
end Erasure.Star

#print axioms Erasure.Star.Thorn.reduced
#print axioms Erasure.Star.Thorn.four
#print axioms Erasure.Star.Thorn.final
