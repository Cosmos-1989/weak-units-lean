module
public import Geometry.JointReplacementFunctor
public import Geometry.SpanAfterLocalization

@[expose] public section

/-! # The common pure target associated to a diagram of complete four-dimensional models -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}

open Theta.Positive Theta.Positive.PureSite
open Theta.Indexed (Labelled Sides)
open Cells Cells.Native

open Cells.Algebraic (source recDiagram)
open Categories (Base)

variable {Y : J ⥤ Pure}

open Ordinary (Relative RelFun)
open Rewriting.Construction.Tower.Replacement (withHoms)

open Categories (weak)
open WeakUnits.Geometry.Localization (original marked exact_cells)
open WeakUnits.Geometry.Localization.ByCylinders (value realize detect)
open scoped WeakUnits.Geometry.Localization.Intrinsic
open SimplicialHo (Related)
variable {A : Fin 2 → J ⥤ Base cellSource}

open Theta.Positive.PureSite
abbrev ThetaModels := Base (thetaModels 4)

def toPure : ThetaModels ⥤ Pure where
  obj X := restrictFull X.val.obj
  map f := Functor.whiskerLeft (pureInclusion 4).op f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

variable (D : J ⥤ ThetaModels)

abbrev commonTarget := replacement (D ⋙ toPure)
abbrev commonUnit : D ⋙ toPure ⟶ commonTarget D := unit (D ⋙ toPure)

theorem target_injective : PositiveFibrant (commonTarget D) := by
  apply replacement_fibrant
  intro x t
  exact Sites.Fibrant.values (D.obj x).val.property.1.1 (op t.unop.val)

theorem common_mono : Mono (commonUnit D) :=
  unit_mono (D ⋙ toPure)

def commonModel (x : J) : ObjectPresentation ((commonTarget D).obj x) where
  model := (D.obj x).val.obj
  complete := (D.obj x).val.property.1
  top := (D.obj x).val.property.2
  map := (commonUnit D).app x
  weak := unit_weak _ x

abbrev comparison {B : J ⥤ Base cellSource} (p : cellNerve B ⟶ commonTarget D) :=
  Compares (target_injective D) p (commonModel D)

theorem compare_diagrams (p : ∀ j, cellNerve (A j) ⟶ commonTarget D)
    (h : ∀ j, comparison D (p j)) :
    Geometry.NaturalFamilies (paired (fun j => unpack (A j)) p) ∧ StrictSpan A :=
  strict_span p (target_injective D) (fun _ => commonModel D) h

end
end WeakUnits.Geometry.Sites.Diagrams
