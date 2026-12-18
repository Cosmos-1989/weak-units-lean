module
public import WeakUnits.BlockProjection
public import WeakUnits.NestedCoordinates

@[expose] public section

/-! # Consecutive positions inside and between vertex blocks -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Pasting (Sub)
variable {B : Collapses C}

namespace Blocks
open Bar (Diagram Change ident seq)
open Ordinary (Fun)
open Row (ord)
open Ordinal (Vtx atVertex)
open Pasting (SimpIso)
variable {I : Type}

open Repetition (Term CatAt shape arrow leg top)
variable {d : Nat} (x : Vtx d → Nat)

def within (i : Vtx d) (j : Fin (x i)) : Fin (length x) :=
  ⟨(pos x i j.castSucc).val,Nat.lt_of_lt_of_le ((same x i _ _).mpr Fin.castSucc_lt_succ)
    (Nat.le_of_lt_succ (pos x i j.succ).isLt)⟩

def jointAt (j : Fin d) : Fin (length x) :=
  ⟨(pos x j.castSucc (Fin.last _)).val,
    Nat.lt_of_lt_of_le (separated x (i := j.castSucc) (j := j.succ) Fin.castSucc_lt_succ _ 0)
      (Nat.le_of_lt_succ (pos x j.succ 0).isLt)⟩

theorem joint_succ (j : Fin d) : (jointAt x j).succ = pos x j.succ 0 := by
  apply Fin.ext
  exact (next x j.castSucc).symm

abbrev IndexAt := (Σ i, Fin (x i)) ⊕ Fin d

def locateEdge : IndexAt x → Fin (length x)
  | .inl p => within x p.1 p.2
  | .inr j => jointAt x j

theorem index_one {i j : Vtx d} {u : Vtx (x i)} {v : Vtx (x j)}
    (h : pos x i u = pos x j v) : i = j :=
  (block x i u).symm.trans ((congrArg (atVertex (collapse x)) h).trans (block x j v))

theorem local_one {i : Vtx d} {u v : Vtx (x i)} (h : pos x i u = pos x i v) : u = v :=
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem avoid (i : Vtx d) (j : Fin (x i)) (l : Fin d) :
    within x i j ≠ jointAt x l := by
  intro e
  have h : pos x i j.castSucc = pos x l.castSucc (Fin.last _) := congrArg Fin.castSucc e
  obtain rfl := (index_one x h).symm
  exact Nat.ne_of_lt j.isLt (congrArg Fin.val (local_one x h))

theorem edge_one : Function.Injective (locateEdge x) := by
  rintro (⟨i,u⟩|j) (⟨l,v⟩|r) h
  · have e : pos x i u.castSucc = pos x l v.castSucc := congrArg Fin.castSucc h
    obtain rfl := index_one x e
    obtain rfl : u = v := Fin.ext (congrArg (@Fin.val (x i + 1)) (local_one x e))
    rfl
  · exact (avoid x i u r h).elim
  · exact (avoid x l v j h.symm).elim
  have e : pos x j.castSucc (Fin.last _) = pos x r.castSucc (Fin.last _) := congrArg Fin.castSucc h
  exact congrArg Sum.inr (Fin.ext (congrArg (@Fin.val (d+1)) (index_one x e)))

theorem edge_onto : Function.Surjective (locateEdge x) := by
  intro k
  obtain ⟨i,u,h⟩ := covers x k.castSucc
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u.isLt) with a|a
  · have b : i.val < d := by
      have c : i.val ≤ d := Nat.le_of_lt_succ i.isLt
      apply Nat.lt_of_not_ge
      intro v
      have w : i.val + 1 = d+1 := by omega
      have e := next x i
      rw [w] at e
      have l : offset x i.val + u.val = k.val := congrArg Fin.val h
      have t : k.val < offset x (d+1) - 1 := k.isLt
      omega
    have r : u = Fin.last _ := Fin.ext a
    subst u
    exact ⟨.inr ⟨i.val,b⟩,Fin.ext (congrArg (@Fin.val (length x + 1)) h)⟩
  exact ⟨.inl ⟨i,⟨u.val,a⟩⟩,Fin.ext (congrArg (@Fin.val (length x + 1)) h)⟩
end Blocks
end
end Unital

end Positive
end WeakUnits.Theta
