module
public import WeakUnits.BlockPositions

@[expose] public section

/-! # The vertex projection and maps out of a sum of blocks -/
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

open Ordinal (arrowOf arrowOf_inc by_vtx)
variable {d : Nat} {x y z : Vtx d → Nat}

theorem by_pos {f g : Arrow (length x) n}
    (h : ∀ i u, atVertex f (pos x i u) = atVertex g (pos x i u)) : f = g := by
  apply by_vtx
  intro v
  obtain ⟨i,u,rfl⟩ := covers x v
  exact h i u

theorem group_le {i j : Vtx d} {u : Vtx (x i)} {v : Vtx (x j)}
    (w : pos x i u ≤ pos x j v) : i ≤ j :=
  Nat.le_of_not_gt (fun t => Nat.not_lt_of_ge w (separated x (i := j) (j := i) t v u))

def group (x : Vtx d → Nat) (v : Vtx (length x)) := (covers x v).choose
def localAt (x : Vtx d → Nat) (v : Vtx (length x)) : Vtx (x (group x v)) :=
  (covers x v).choose_spec.choose

theorem recombine (x : Vtx d → Nat) (v : Vtx (length x)) :
    pos x (group x v) (localAt x v) = v := (covers x v).choose_spec.choose_spec

theorem group_mono {u v : Vtx (length x)} (e : u ≤ v) : group x u ≤ group x v :=
  group_le (u := localAt x u) (v := localAt x v)
    (by rw [recombine,recombine]; exact e)

def collapse (x : Vtx d → Nat) : Arrow (length x) d where
  atV i hi := (group x ⟨i,Nat.lt_succ_of_le hi⟩).val
  bound _ _ := Nat.le_of_lt_succ (group x _).isLt
  mono i j a b h := group_mono (x := x) (u := ⟨i,Nat.lt_succ_of_le a⟩)
    (v := ⟨j,Nat.lt_succ_of_le b⟩) h

theorem block (x : Vtx d → Nat) (i : Vtx d) (v : Vtx (x i)) :
    atVertex (collapse x) (pos x i v) = i :=
  let e := recombine x (pos x i v)
  Fin.ext (Nat.le_antisymm (group_le (Fin.le_of_eq e)) (group_le (Fin.le_of_eq e.symm)))

theorem onto (x : Vtx d → Nat) : Ordinal.Surj (collapse x) :=
  fun i => ⟨_,block x i 0⟩

def assemble (f : ∀ i, Vtx (x i) → Vtx n) (v : Vtx (length x)) : Vtx n :=
  f (group x v) (localAt x v)

theorem unique_pos (f : ∀ i, Vtx (x i) → Vtx n) {i j : Vtx d} {u : Vtx (x i)} {v : Vtx (x j)}
    (h : pos x i u = pos x j v) : f i u = f j v := by
  have e : i = j := (block x i u).symm.trans
    ((congrArg (atVertex (collapse x)) h).trans (block x j v))
  subst j
  exact congrArg _ (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))

theorem assembled (f : ∀ i, Vtx (x i) → Vtx n) (i : Vtx d) (u : Vtx (x i)) :
    assemble (x := x) f (pos x i u) = f i u := unique_pos f (recombine x _)

end Blocks
end
end Unital

end Positive
end WeakUnits.Theta
