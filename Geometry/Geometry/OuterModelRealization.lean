module
public import Geometry.OuterStrictLevels

@[expose] public section

/-! # Realization of the entire semisimplicial strict source, including its degree zero -/
namespace WeakUnits.Geometry.GlobularRows
open CategoryTheory Limits Sites Theta Theta.Site Theta.Positive Cells.Native
open StrictProducts (Source)
open Sites.MarkedCompletion
open Sites.MarkedCompletion.Rows (OuterIndex)
open Rect.Prolong.Tables (Names MarkedTable entry)
open ModelFor.Rows (row piece face)
noncomputable section
variable {n : ℕ} {I J : Type} (F : J → MarkedCompletion.PositiveDiagram n)
    {q : I → I → J} (D : MarkedTable (MarkedCompletion.Family.tags F) q)
    (U : ∀ i, ModelFor (F i).marking)
open MarkedCompletion.Rows (source)
open CategoryTheory.Functor (isoWhiskerLeft isoWhiskerRight)
open Rect.Prolong.Tables (ProductCompatible)

def realizedLevels :
    levels F D U ⋙ (GlobularCylinder.nerve n ⋙ MarkedCompletion.realization n) ≅
      source F D ⋙ MarkedCompletion.realization n :=
  isoWhiskerRight (nerveLevels F D U) (MarkedCompletion.realization n)

def prescribedLevels :
    levels F D U ⋙ (GlobularCylinder.nerve n ⋙ prescribedFunctor n) ≅
      source F D ⋙ MarkedCompletion.realization n :=
  (isoWhiskerLeft (levels F D U ⋙ GlobularCylinder.nerve n) (MarkedCompletion.comparison n)).symm ≪≫
    realizedLevels F D U

variable {E : Type*} [Category* E] {L : Full (theta n) ⥤ E}

def localized (h : ProductCompatible (MarkedCompletion.Family.tags F))
    (w : (pointwise _).IsInvertedBy L) :
    (levels F D U ⋙ (GlobularCylinder.nerve n ⋙ MarkedCompletion.realization n)) ⋙ L ≅
      MarkedCompletion.Rows.Total.diagram D.table ⋙ L :=
  isoWhiskerRight (realizedLevels F D U) L ≪≫
    (MarkedCompletion.Rows.presentation F D h).iso F D w

def localizedPrescribed (h : ProductCompatible (MarkedCompletion.Family.tags F))
    (w : (pointwise _).IsInvertedBy L) :
    (levels F D U ⋙ (GlobularCylinder.nerve n ⋙ prescribedFunctor n)) ⋙ L ≅
      MarkedCompletion.Rows.Total.diagram D.table ⋙ L :=
  isoWhiskerRight (prescribedLevels F D U) L ≪≫
    (MarkedCompletion.Rows.presentation F D h).iso F D w

end
end WeakUnits.Geometry.GlobularRows
