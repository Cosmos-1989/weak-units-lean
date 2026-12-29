module
public import Geometry.AllDiscreteLabels
public import Geometry.DiscreteCylinderTheorem

@[expose] public section

/-! # Corollary 15.2 with strict labels, recognized cells and both localizations -/

namespace WeakUnits.Geometry.Localization.Wreath.Tuples
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Localization.Diagrams
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open Theta.Direct (UniversalRealization Presentation backward spaces space_laws space_ids)
open Theta.Direct.Grid
open Theta.Positive.Rect.Direct (models)
open Tamsamani.Recursive.Essential (tupleSets)
open Cells.Algebraic (source)
noncomputable section
open Joyal.Marked (IsLocalization)
open SimplicialHo (Related)

open Tamsamani.Named (SetAction labels)
open Theta.Direct (ThetaAction)
open NamedLabels (Complete)
variable (R : UniversalRealization)

structure LabelledResult (R : UniversalRealization) : Prop where
  discrete : Tamsamani.Named.Comparison (tuples R.functor) (sectionOf backward)
  localized : Results (tuples R.functor) (sectionOf backward)
  all : ∀ A : source.Obj, Complete (R.labels A) (labels R A)
  maps : ∀ {A B : source.Obj} (f : source.Hom A B),
    ThetaAction (R.labels A) (R.labels B) f.val (R.map f) ∧
    SetAction (labels R A) (labels R B) f.val ((tuples R.functor).map f)

theorem labelled (R : UniversalRealization) : LabelledResult R where
  discrete := Tamsamani.Named.universal R
  localized := corollary_15_2 R
  all A := NamedLabels.complete (Tamsamani.Named.stage (R.object A)) (R.truncated A) _
  maps f := ⟨R.labelled_at f,Tamsamani.Named.natural R f⟩

theorem labelled_cylinders :
    LabelledResult Cylinders.model ∧
    Results Cylinders.functor backward ∧
    Triangle (tuples Cylinders.functor) (fromSets 4) Cylinders.functor ∧
    Triangle (tuples Cylinders.functor) (completeGrid 4)
      (Cylinders.functor.follow (restrictGrid 4)) ∧
    Triangle (toSets 4) (sectionOf backward) backward :=
  ⟨labelled _,(joint Cylinders.model).2.1,cylinders.2⟩

end
end WeakUnits.Geometry.Localization.Wreath.Tuples
