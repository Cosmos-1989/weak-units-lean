module
public import Geometry.PureModelValue
public import Geometry.StrictSourceDiagrams

@[expose] public section

/-! # The pure nerve and the comparison condition on ordinary diagrams of strict four-categories -/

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
abbrev Pure := PositiveDiagram (PureSite.arrows 4)

abbrev sourceNerve (A : J ⥤ Base Algebraic.source) :=
  Theta.Indexed.View.height₄.source (recDiagram (sourceData A)).strict

theorem no_auxiliary_value (A : J ⥤ Base Algebraic.source) : EmptyAt (discreteData (sourceNerve A)) :=
  fun _ _ t => Empty.elim t

def pureNerve (A : J ⥤ Base Algebraic.source) : J ⥤ Pure :=
  restrictIndex (discreteData (sourceNerve A))

def naturalLabels (A : J ⥤ Base Algebraic.source) (Y : J ⥤ Pure) :
    (pureNerve A ⟶ Y) ≃ Algebraic.Labels (sourceData A) (extend Y) where
  toFun p := ⟨pureLabels _ (no_auxiliary_value A) Y p⟩
  invFun b := (pureLabels _ (no_auxiliary_value A) Y).symm b.label
  left_inv := (pureLabels _ (no_auxiliary_value A) Y).symm_apply_apply
  right_inv b := congrArg Labelled.mk
    ((pureLabels _ (no_auxiliary_value A) Y).apply_symm_apply b.label)

variable {A : J ⥤ Base Algebraic.source} {Y : J ⥤ Pure}

def Compares (h : PositiveFibrant Y) (p : pureNerve A ⟶ Y)
    (u : ∀ x, ObjectPresentation (Y.obj x)) : Prop :=
  ∀ x : J, Theta.Indexed.PureRows.Comparison ((u x).toPresentation h) ((naturalLabels A Y p).mark x)

theorem compares_iff (h : PositiveFibrant Y) (p : pureNerve A ⟶ Y)
    (u : ∀ x, ObjectPresentation (Y.obj x)) :
    Compares h p u ↔ ∀ x : J, Theta.Indexed.ComponentComparison ((naturalLabels A Y p).mark x) :=
  forall_congr' fun x => Theta.Indexed.PureRows.section_nine ((complete_iff _).mp (u x).complete)
    ((truncated_iff _).mp (u x).top) ((u x).toPresentation h)

end
end WeakUnits.Geometry.Sites.Diagrams
