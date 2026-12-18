module
public import WeakUnits.BlockProjection

@[expose] public section

/-! # Functoriality of the ordered sum of injective maps -/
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

abbrev arrows (x y : Vtx d → Nat) := (cat (Vtx d)).Hom x y

variable (f : arrows x y)

def act (f : arrows x y) (i : Vtx d) (v : Vtx (x i)) :=
  pos y i (atVertex (f i).val v)

theorem preserves : ∀ u v, u < v → assemble (x := x) (act f) u < assemble (x := x) (act f) v := by
  intro u v h
  obtain ⟨i,u,rfl⟩ := covers x u
  obtain ⟨j,v,rfl⟩ := covers x v
  rw [assembled,assembled]
  rcases Nat.eq_or_lt_of_le (group_le (Fin.le_of_lt h)) with e|e
  · obtain rfl := Fin.ext (show i.val = j.val from e)
    exact (same y i _ _).mpr (Ordinal.lt (f i).property ((same x i _ _).mp h))
  exact separated y (i := i) (j := j) e _ _

def total (f : arrows x y) : Arrow (length x) (length y) :=
  arrowOf _ (preserves f)

theorem total_inc : Increasing (total f) := arrowOf_inc _ _

theorem total_at (i : Vtx d) (u : Vtx (x i)) :
    atVertex (total f) (pos x i u) = pos y i (atVertex (f i).val u) :=
  assembled (x := x) (act f) i u

theorem over : (total f).comp (collapse y) = collapse x := by
  apply by_pos
  intro i u
  exact (congrArg (atVertex (collapse y)) (total_at f i u)).trans
    ((block y i _).trans (block x i u).symm)

theorem total_one (x : Vtx d → Nat) :
    total ((cat (Vtx d)).one x) = Arrow.ident (length x) :=
  by_pos (fun i u => total_at _ i u)

theorem total_mul (g : arrows y z) :
    total ((cat (Vtx d)).mul f g) = (total f).comp (total g) := by
  apply by_pos
  intro i u
  exact (total_at _ i u).trans
    (((congrArg (atVertex (total g)) (total_at f i u)).trans (total_at g i _)).symm)

def place (x : Vtx d → Nat) (i : Vtx d) : Arrow (x i) (length x) :=
  arrowOf (pos x i) (fun u v => (same x i u v).mpr)

theorem place_inc (x : Vtx d → Nat) (i : Vtx d) : Increasing (place x i) :=
  arrowOf_inc _ _

theorem place_comp (i : Vtx d) : (place x i).comp (total f) = (f i).val.comp (place y i) :=
  by_vtx (fun v => total_at f i v)

end Blocks
end
end Unital

end Positive
end WeakUnits.Theta
