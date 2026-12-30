module
public import Geometry.ChoiceFreeUnitCriterion
public import Geometry.ModelHomotopyClasses
public import WeakUnits.NaturalAssociativity

@[expose] public section

/-! # Associativity as a path in the mapping space and in the localized category -/
namespace WeakUnits.Geometry.Units.Local
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Cells Cells.Native Cells.Native.Tower Cells.Native.Tower.Coord
open Cells.Native.Tower.Tensor
open Categories (Base weak)
open Sites (simplicial transform pointwise_fibrant)
open Sites.Presented (completeTheta allTheta)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open WeakUnits.Geometry.Localization (quasi quasiUnit intoHo exact_marks iso_edge saturated_presheaves)
variable {n : ℕ} {M N : Pre (theta n)}
variable {B : Type} {d w : ℕ} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)
open Coherent (H Choices)
open RealizedProduct (underlying fixed)

open RealizedProduct (Same)
open Coherent (leftAssociated rightAssociated)

theorem local_eq (c : Outer.CompleteSegal M) (d : Outer.CompleteSegal N)
    {f g : Transform M N} :
    (intoHo (allTheta n)).map (arrow c d f) =
      (intoHo (allTheta n)).map (arrow c d g) ↔ Same f g := by
  let X := (object c).1
  let Y := (object d).1
  have e (u : Transform M N) := (completeTheta n).localHom_map
    (U := X) (V := Y) (arrow c d u)
  rw [← e f,← e g]
  exact ((completeTheta n).localHom X Y).injective.eq_iff.trans
    (Sites.same (f := transform f) (g := transform g))

theorem triple_complete (U : Tower w A.next n) (i j k l : A.X a) :
    Outer.CompleteSegal (Coherent.triple U i j k l) :=
  Assembly.binary_complete (Assembly.binary_complete (homComplete U i j)
    (homComplete U j k)) (homComplete U k l)

variable (r : U.Recursive) (i j k l : A.X a)
include r

theorem path_associativity :
    Joined (Geometry.vertex _ (leftAssociated D i j k l).plain)
      (Geometry.vertex _ (rightAssociated D i j k l).plain) :=
  ComponentsOfSpace.joined_iff.mpr (Coherent.associative D r i j k l)

theorem associative :
    (intoHo (allTheta n)).map (arrow (triple_complete U i j k l) (homComplete U i l)
      (leftAssociated D i j k l)) =
    (intoHo (allTheta n)).map (arrow (triple_complete U i j k l) (homComplete U i l)
      (rightAssociated D i j k l)) :=
  (local_eq _ _).mpr (Coherent.associative D r i j k l)

end
end WeakUnits.Geometry.Units.Local
