module
public import Geometry.LabelledArrowCorrespondence
public import Geometry.DiagonalPresheafClasses
public import WeakUnits.NormalizedMappingSpan

@[expose] public section

/-! # Equality in the diagonal homotopy category via either labelled mapping model -/
namespace WeakUnits.Geometry.Localization.VertexTracks
open CategoryTheory Opposite Tamsamani
open scoped Simplicial
noncomputable section
open Rezk.Kan
open Ordinary (Relative RelFun)
open SSet.HomotopyCategory (homMk)
open Theta.Positive (Related)
open Theta.Positive.Rect.Multi (diagrams)
open Theta.Positive.Rect.Algebra.DwyerKan (algebraic algebraic_ids)
open Enriched.ViaModels renaming point → atArrow, comparison → comparisonMap
variable {n : ℕ}

theorem faithful_classes {C : Relative.{1,0}} {J : Theta.Cat} {M : Theta.Pre J → Prop}
    {F : RelFun C (diagrams M)} {a : MG.Ids C} (P : Enriched.ViaModels.Comparison F a)
    {X Y : C.Obj} (f g : C.Hom X Y) :
    homMk (edgeOf a f) = homMk (edgeOf a g) ↔ Related (F.map f) (F.map g) := by
  let b := comparisonMap P X Y
  have h := (Enriched.ViaModels.equivalence P X Y).classes ()
  have t := detects (CSS.isComplete C) (x := MG.objectOf a X) (y := MG.objectOf a Y)
    (point a f) (point a g)
  refine t.trans ?_
  unfold point
  rw [← atArrow P f 0,← atArrow P g 0]
  exact ⟨fun e => h.1 e,fun e => congrArg (pcMap (n := 0) b ()) e⟩

open Theta.Positive.Rect.Algebra.DwyerKan.DiagonalModel (model normalized)
variable {X Y : (algebraic n).Obj}

theorem labelled (f g : (algebraic n).Hom X Y) :
    homMk (edgeOf (algebraic_ids n) f) = homMk (edgeOf (algebraic_ids n) g) ↔
      Related ((Theta.Positive.Rect.Algebra.DwyerKan.DiagonalModel.model n).map f)
        ((Theta.Positive.Rect.Algebra.DwyerKan.DiagonalModel.model n).map g) :=
  faithful_classes (LabelledAlgebras.dataFor n) f g

theorem normalized_classes (f g : (algebraic n).Hom X Y) :
    homMk (edgeOf (algebraic_ids n) f) = homMk (edgeOf (algebraic_ids n) g) ↔
      Related ((normalized n).map f) ((normalized n).map g) :=
  (labelled f g).trans (Theta.Positive.Rect.Algebra.DwyerKan.DiagonalModel.classes f g)

end
end WeakUnits.Geometry.Localization.VertexTracks
