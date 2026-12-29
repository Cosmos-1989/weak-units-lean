module
public import Geometry.OuterLocalizationLimits
public import WeakUnits.LabelledMappingModel

@[expose] public section

/-! # Arrow fibres of the localization of labelled algebras at Dwyer–Kan equivalences -/
namespace WeakUnits.Geometry.Localization.LabelledAlgebras
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan
open Theta.Positive.Rect.Multi (Fold)
open Theta.Positive.Rect.Multi.Presentation renaming folded → foldedTheory
open Theta.Positive.Rect.Algebra.DwyerKan renaming realize → realizeOuter
open Theta.Positive.Rect.Algebra.DwyerKan
open Rezk.Kan.Enriched.ViaModels
open SegalFibre (Detected detect)
variable {I : Type} {n : ℕ}

open Theta.Positive.Rect.Algebra (Diagram)
variable (L K D : (algebraic n).Obj)

scoped instance multiplicative (n : ℕ) : (Categories.weak (algebraic n)).IsMultiplicative :=
  Strings.multiplicative (algebraic_laws n) (algebraic_ids n)

def dataFor (n : ℕ) : Enriched.ViaModels.Comparison (DiagonalModel.model n) (algebraic_ids n) :=
  DiagonalModel.representation (Enrichment.presents (foldedTheory (n+1)))

open TupleFrame (enter leave)
abbrev arrows := Enriched.ViaModels.space (DiagonalModel.model n) L K

def realizeMaps : Large.lifted (arrows L K) ⟶ HomSpace (C := algebraic n) L K :=
  Large.induced ((leave _).comp (Enriched.ViaModels.comparison (dataFor n) L K))

theorem mapping : Detected (realizeMaps L K) := by
  have a : Rezk.Kan.Invertible (leave (arrows L K)) := ⟨enter _,.refl _,.refl _⟩
  exact detect (a.comp (Enriched.ViaModels.equivalence (dataFor n) L K))

theorem ordinary (f : (algebraic n).Hom L K) :
    ((realizeMaps L K).app (op ⦋0⦌) (ULift.up ((DiagonalModel.model n).map f).plain)).val =
      (MG.localize (algebraic_ids n)).app (p := MG.edge) (k := 0) (MG.segment (A := algebraic n) f) :=
  congrArg Subtype.val (Enriched.ViaModels.point (dataFor n) f 0)

theorem composition :
    MG.Square (algebraic_ids n) L K D
      (Enriched.multiply ((DiagonalModel.model n).obj L) ((DiagonalModel.model n).obj K)
        ((DiagonalModel.model n).obj D))
      (Enriched.ViaModels.comparison (dataFor n) L K)
      (Enriched.ViaModels.comparison (dataFor n) K D)
      (Enriched.ViaModels.comparison (dataFor n) L D) :=
  Enriched.ViaModels.product (dataFor n) L K D

end
end WeakUnits.Geometry.Localization.LabelledAlgebras
