module
public import Geometry.TrianglesGiveInverses

@[expose] public section

/-! # Corollary 15.2 over the same full fourfold target in any presentation -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {m n k : ℕ}
open Rezk.Kan hiding pre post
variable {X Y Z : SSet.{1}}
variable {F : RelFun C D} {G : RelFun D C}
open SegalFibre (Detected)
open Tamsamani
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi

open SimplicialHo (Related Pair Categorical)
open Joyal.Marked (IsLocalization)
variable {i : original C ⟶ X} {j : original D ⟶ Y} {p : X ⟶ Y} {q : Y ⟶ X}
open Joyal.Image (Range Linked into incl Onto)
open Joyal (full fullLift)
open Cells.Native
variable {P : Base D → Prop}

open Sites.Presented (thetaInclusion thetaImage theta_membership allTheta)
open scoped WeakUnits.Geometry.Multi.Global
open Multi.Global (gridInclusion gridImage grid_membership allComplete)
open Theta.Positive.Rect.Direct (TopDiscrete)

open Multi (tamsamani)
variable {T : SSet.{1}} {u : original (allComplete 4) ⟶ T}

abbrev gridTarget (u : original (allComplete 4) ⟶ T) := targetOf u (gridCondition 4)

/-- Both units are the actual comparison maps into the unrestricted
model, factored through the same full subcategory. The comparison
triangles with the two functors of the corollary commute up to natural
equivalence. -/
theorem corollary_15_2_target (h : IsLocalization (marked (allComplete 4)) u) :
    ∃ (c : original (Globular.source 4) ⟶ gridTarget u)
      (t : original (tamsamani 4) ⟶ gridTarget u),
      c ≫ forgetProperty u (gridCondition 4) = originalMap strictGrid ≫ u ∧
      t ≫ forgetProperty u (gridCondition 4) = originalMap (tamsamaniGrid 4) ≫ u ∧
      OverTarget ((Multi.realize 4).follow (Multi.D 4))
        ((Multi.Global.forward 4).follow Multi.choose) c t := by
  obtain ⟨c,⟨a,v⟩,_⟩ := strict_grid_target.localizes h
  obtain ⟨t,⟨b,w⟩,_⟩ := (proposition_15_1_target 4).localizes h
  refine ⟨c,t,v,w,a,b,?_,?_⟩
  · exact common_triangle (A := Multi.realize 4) (I := gridInclusion 4)
      (Multi.Global.proposition_15_1 4) h v w
  exact common_triangle (A := Multi.Global.forward 4) (I := gridInclusion 4)
    Multi.globular h w v

/-- This proof uses the two presentations over a common target. -/
theorem via_grid (h : IsLocalization (marked (allComplete 4)) u) :
    Independent ((Multi.realize 4).follow (Multi.D 4))
      ((Multi.Global.forward 4).follow Multi.choose) := by
  obtain ⟨_,_,_,_,d⟩ := corollary_15_2_target h
  exact d.independent

end
end WeakUnits.Geometry.Localization
