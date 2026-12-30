module
public import Geometry.PrescribedImage

@[expose] public section

/-! # Essential surjectivity by the specified strict enrichments inside the full target -/
namespace WeakUnits.Geometry.Localization.Recursive
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses)
open Cells.Native
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Multi.Global WeakUnits.Geometry.Sites.Presented
open scoped WeakUnits.Geometry.RecursiveEnrichment
open Sites.Presented (allTheta thetaInclusion thetaImage weakTheta truncateTheta)
open Multi.Global (allComplete gridInclusion gridImage weakGrid truncateGrid)
open Sites.Diagrams.Free.Enriched (reconstruct exact_enriched grid gridBack grid_inverses)
open Sites.PrescribedFillers.Tower.Enriched (comparison_on_models)
open Joyal.Marked (IsLocalization)
open Joyal.Image (into incl)
variable {Y : SSet.{1}}
open Multi.Iteration.Iterated (Level stages)
open scoped WeakUnits.Geometry.Multi.Iteration.Iterated.Level
variable {n : ℕ}
open Joyal.Image (Linked)
open Sites.Skeleton.Selection.Recursive
open Sites.MarkedCompletion
variable {j : original (allTheta 4) ⟶ Y} {X : Sites.Full (Theta.theta 4)}
    (c : Sites.Complete X) (t : Sites.Truncated X)
variable (l : original (Enrichment.relative 3) ⟶ W j)
    (e : l ≫ forgetProperty j (thetaCondition 4) = originalMap ambient ≫ j)

abbrev selectedSource : Base (Enrichment.relative 3) := ⟨data c t⟩

abbrev namedVertex {C : Relative.{1,0}} (x : Base C) : (original C) _⦋0⦌ :=
  CategoryTheory.nerveEquiv.symm x

theorem nerve_vertex {C D : Relative.{1,0}} (F : RelFun C D) (x : Base C) :
    (originalMap F).app _ (namedVertex x) = namedVertex ((localizer F).functor.obj x) :=
  CategoryTheory.nerveMap_app_mk₀ (localizer F).functor x

theorem value {C D : Relative.{1,0}} {Z : SSet.{1}} {L : original C ⟶ Z} {J : original D ⟶ Y}
    {F : RelFun C D} {i : Z ⟶ Y} (a : L ≫ i = originalMap F ≫ J) (x : Base C) :
    i.app _ (L.app _ (namedVertex x)) = J.app _ (namedVertex ((localizer F).functor.obj x)) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app a (op ⦋0⦌)) (namedVertex x)).trans
    (congrArg (J.app (op ⦋0⦌)) (nerve_vertex F x))

theorem ambient_object (A : Enrichment.Category 3) :
    (localizer ambient).functor.obj ⟨A⟩ = atSource A := rfl

include e

theorem underlying :
    (l.app _ (namedVertex (selectedSource c t))).val =
      j.app _ (namedVertex (atSource (data c t))) := by
  have h := value (F := ambient) e (selectedSource c t)
  rw [show (localizer ambient).functor.obj (selectedSource c t) = atSource (data c t) from
    ambient_object _] at h
  exact h

theorem selected_onto (b : IsLocalization (marked (allTheta 4)) j) (y : (W j) _⦋0⦌) :
    ∃ (D : Sites.Full (Theta.theta 4)) (a : Sites.Complete D) (u : Sites.Truncated D),
      PrescribedRealization a u ∧ Carries a u j ∧
      Linked (X := W j) (l.app _ (namedVertex (selectedSource a u))) y := by
  let _ := b.target
  obtain ⟨D,a,u,r,v,h⟩ := (image_iff b y.val).mp (Joyal.full_at y)
  refine ⟨D,a,u,r,v,?_⟩
  apply Joyal.Image.full_linked (P := RepresentsProperty j (thetaCondition 4))
  rw [underlying a u l e]
  exact h

end
end WeakUnits.Geometry.Localization.Recursive
