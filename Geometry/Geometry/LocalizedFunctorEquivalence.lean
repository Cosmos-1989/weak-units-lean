module
public import Geometry.FunctorCategoryModels
public import Geometry.CylinderFunctorCategories

@[expose] public section

/-! # Comparing arbitrary ordinary localizations of relative functor categories -/

namespace WeakUnits.Geometry.Localization.Diagrams
open CategoryTheory Opposite Categories
open scoped Simplicial
open Ordinary (Relative RelFun DiagramInverses SingleRefinement LocalizedInverses)
open Rezk.Kan (RelativeIso)
open Sites.Diagrams (sourceData sourceFunctor)
noncomputable section
variable {J : Type} [Category.{0} J] {I : Relative.{0,0}} {C D E : Relative.{1,0}}

open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Multi.Global
open Cells.Native ByCylinders

variable {M N : Type*} [Category* M] [Category* N] {W : MorphismProperty J}

def Paired (F : RelFun C D) (G : RelFun D C)
    (L : Models W C ⥤ M) (R : Models W D ⥤ N) : Prop :=
  ∃ e : M ≌ N, Nonempty (post W F ⋙ R ≅ L ⋙ e.functor) ∧
    Nonempty (post W G ⋙ L ≅ R ⋙ e.inverse)

theorem paired {F : RelFun C D} {G : RelFun D C}
    (L : Models W C ⥤ M) (R : Models W D ⥤ N)
    [L.IsLocalization (pointwise W C)] [R.IsLocalization (pointwise W D)]
    (h : LocalizedInverses (applyTo W F) (applyTo W G)) :
    Paired F G L R := by
  let _ := pull_localization W L
  let _ := pull_localization W R
  obtain ⟨p⟩ := h.adjunction
  obtain ⟨e,⟨a⟩,⟨b⟩⟩ := Categories.paired (F := applyTo W F) (G := applyTo W G)
    (unpack W C ⋙ L) (unpack W D ⋙ R) p
  exact ⟨e,⟨Functor.isoWhiskerLeft (pack W C) a⟩,⟨Functor.isoWhiskerLeft (pack W D) b⟩⟩

variable (L : Models W (CellModel.source 4) ⥤ M)
    [L.IsLocalization (pointwise W (CellModel.source 4))]

theorem paired_theta (R : Models W (Sites.thetaModels 4) ⥤ N)
    [R.IsLocalization (pointwise W (Sites.thetaModels 4))] :
    Paired (ByCylinders.realize 4) ByCylinders.choose L R :=
  paired L R (theta_comparison W).diagrams.localized.higher

theorem paired_grid (R : Models W (Multi.complete 4) ⥤ N)
    [R.IsLocalization (pointwise W (Multi.complete 4))] :
    Paired grid fromGrid L R :=
  paired L R (grid_comparison W).diagrams.localized.higher

theorem paired_sets (R : Models W (Multi.tamsamani 4) ⥤ N)
    [R.IsLocalization (pointwise W (Multi.tamsamani 4))] :
    Paired toTamsamani ofTamsamani L R :=
  paired L R (sets_comparison W).diagrams.localized.higher

end
end WeakUnits.Geometry.Localization.Diagrams
