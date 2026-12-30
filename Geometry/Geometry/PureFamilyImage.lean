module
public import Geometry.LocalizedFamilyTests
public import Geometry.LocalizedIsomorphismAction

@[expose] public section

/-! # Essential image of the pure restriction after localization of diagrams -/
namespace WeakUnits.Geometry.Sites.Diagrams.Families.Universal
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Indexed (Source Parts StrictAction Sides)
open Theta.Indexed.Computads Theta.Indexed.CellLevel
open Theta.Positive.PureSite.Extension
open Cells Cells.Native Cells.Native.Levels
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure} {Z : Source (Index J) (siteCat 4)}

open Categories (Base)
open scoped WeakUnits.Geometry.Localization.Intrinsic
open WeakUnits.Geometry.Localization Rezk.Kan Joyal.Marked
variable {K : SSet.{1}} {i : WeakUnits.Geometry.Localization.original (PureAmbient.diagrams (PureSite.arrows 4)) ⟶ K}
open PureAmbient.Families
open Prescribed.Universal (IsComparison comparison_iff)
variable {B : Fin 2 → J ⥤ Base cellSource}
    {L : SSet.{1}} {j : WeakUnits.Geometry.Localization.original (PureAmbient.Families.family J (PureSite.arrows 4)) ⟶ L}
/-- A presentation after localization of the functor category. -/
def InImage (j : WeakUnits.Geometry.Localization.original
    (PureAmbient.Families.family J (PureSite.arrows 4)) ⟶ L) (T : J ⥤ Pure) : Prop :=
  ∃ D : J ⥤ ThetaModels,
    Nonempty ((chosenHo j).obj (atObj (D ⋙ toPure)) ≅ (chosenHo j).obj (atObj T))

theorem inImage_iff (n : IsLocalization (marked _) j) (h : PositiveFibrant T) :
    InImage j T ↔ ∃ D : J ⥤ ThetaModels, ∃ f : D ⋙ toPure ⟶ T,
      ∀ x t, Small.weak ((f.app x).app t) := by
  unfold InImage
  exact exists_congr fun D => Targets.iso_iff n
    (PureAmbient.Families.saturated J (PureSite.arrows 4)) (PureAmbient.Families.target h)
    (A := atObj (D ⋙ toPure)) (B := atObj T)

theorem objectwise (m : IsLocalization (marked _) i) (n : IsLocalization (marked _) j)
    (d : InImage j T) (x : J) : PureAmbient.PresentedAt i (T.obj x) := by
  obtain ⟨D,⟨e⟩⟩ := d
  exact ⟨(D.obj x).val.obj,(D.obj x).val.property.1,(D.obj x).val.property.2,
    ⟨Targets.sendIso n m (point _ x) (A := atObj (D ⋙ toPure)) (B := atObj T) e⟩⟩

theorem common_image (n : IsLocalization (marked _) j) (D : J ⥤ ThetaModels) :
    InImage j (commonTarget D) :=
  (inImage_iff n (target_injective D)).mpr ⟨D,commonUnit D,unit_weak _⟩

end
end WeakUnits.Geometry.Sites.Diagrams.Families.Universal
