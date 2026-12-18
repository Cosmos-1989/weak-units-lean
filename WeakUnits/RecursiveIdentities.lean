module
public import WeakUnits.RecursiveSource

@[expose] public section

/-! # Recognition of all weak unit representatives by their realized translations -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

namespace FourNerve
variable {U V L : Four.{0}} (u : StrictMap U V) (v : StrictMap V L)

open Labels (FamilyOf down Correct Related)
open Labels.Arrays (LayerTest)
open Rect.Prolong.Tables (ProductCompatible)

open Native.String (point bead readBead peel)
open Labels.Arrays (UnitMarking IsIdentity Closed)
open Labels (atoms ClassOf)
open Disks (globes)

open Labels.Arrays (Admits WeakAt point_marks point_acts)

namespace Recursive
variable (r : Recursive U) (s : Recursive V)

def unit₁ {a} {x : (objects U.O).X a} (v : Cells.Hom U.one x x) :=
  WeakAt (U := D₀ U) (N := first U) (n := 3) (h := by decide) (x := x)
    (r.row₀.closed a) (point (second U) v)

theorem unit₁_iff {a} {x : (objects U.O).X a} (v : Cells.Hom U.one x x) :
    r.unit₁ v ↔ Acts U.one 0 rfl U.rel1 v := by
  refine (r.quasi.level₀.weak_at (point (second U) v)).trans ?_
  exact point_acts (n := 2) (L := U.one) (K := second U) (j' := by decide) (h := by decide)
    (F := D₀ U) r.comparisons.rel₁ v

def unit₂ {a} {x : (U.one).X a} (v : Cells.Hom U.two x x) :=
  WeakAt (U := D₁ U) (N := second U) (n := 2) (h := by decide) (x := x)
    (r.row₁.closed a) (point (third U) v)

theorem unit₂_iff {a} {x : (U.one).X a} (v : Cells.Hom U.two x x) :
    r.unit₂ v ↔ Acts U.two 1 rfl U.rel2 v := by
  refine (r.quasi.level₁.weak_at (point (third U) v)).trans ?_
  exact point_acts (n := 1) (L := U.two) (K := third U) (j' := by decide) (h := by decide)
    (F := D₁ U) r.comparisons.rel₂ v

def unit₃ {a} {x : (U.two).X a} (v : Cells.Hom U.three x x) :=
  WeakAt (U := D₂ U) (N := third U) (n := 1) (h := by decide) (x := x)
    (r.row₂.closed a) (point (last U) v)

theorem unit₃_iff {a} {x : (U.two).X a} (v : Cells.Hom U.three x x) :
    r.unit₃ v ↔ Acts U.three 2 rfl U.rel3 v := by
  refine (r.quasi.level₂.weak_at (point (last U) v)).trans ?_
  exact point_acts (n := 0) (L := U.three) (K := last U) (j' := by decide) (h := by decide)
    (F := D₂ U) r.comparisons.rel₃ v

def unit₄ {a} {x : (U.three).X a} (v : Cells.Hom U.four x x) :=
  WeakAt (U := D₃ U) (N := last U) (n := 0) (h := by decide) (x := x)
    (r.row₃.closed a) v

theorem unit₄_iff {a} {x : (U.three).X a} (v : Cells.Hom U.four x x) :
    r.unit₄ v ↔ Acts U.four 3 rfl U.equal4 v := by
  refine (r.quasi.level₃.weak_at v).trans ?_
  unfold IsIdentity
  rw [Labels.ground_eq]
  exact Iff.rfl

end Recursive

end FourNerve
end Native
end
end WeakUnits.Cells
