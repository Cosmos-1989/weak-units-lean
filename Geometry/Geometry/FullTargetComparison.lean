module
public import Geometry.FullThetaTarget
public import Geometry.FullGridTarget

@[expose] public section

/-! # The comparison through the common full subquasicategory agrees with the original corollary -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {T K : SSet.{1}}
open Rezk.Kan hiding pre post
open Joyal.Marked (Inverts ExtensionTest IsLocalization inverting)
open SimplicialHo (Inverses Categorical Pair diagrams Related)

open Joyal.Image (Linked Range Onto)
open Joyal.Prism (atPoint endAt Good)
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
open Joyal.Image (FullImage Essential into incl)

open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open Cells Cells.Native
open Multi.Global (weakGrid gridInclusion gridImage truncateGrid intoGrid outOfGrid)

variable [(weak E).IsMultiplicative]

theorem composeQuasi (F : RelFun C D) (G : RelFun D E) :
    Related (inducedQuasi F ≫ inducedQuasi G) (inducedQuasi (F.follow G)) := by
  let _ := isQuasi E
  apply unique_quasi (C := C)
  rw [← Category.assoc,quasiUnit_natural,Category.assoc,quasiUnit_natural,quasiUnit_natural]
  exact (Category.assoc (originalMap F) (originalMap G) _).symm

theorem compare_through {X : SSet.{1}} {i : quasi D ⟶ X} {r : X ⟶ quasi D}
    (h : FullImage i r) (F : RelFun C D) (G : RelFun D E) :
    Related (inducedQuasi (F.follow G))
      ((inducedQuasi F ≫ into i) ≫ incl i ≫ r ≫ inducedQuasi G) := by
  let _ := isQuasi E
  have t := Joyal.related_pre (Joyal.related_post h.unit (inducedQuasi G)) (inducedQuasi F)
  rw [Category.id_comp,Category.assoc,Category.assoc] at t
  rw [Category.assoc]
  exact SimplicialHo.Same.related ⟨(composeQuasi F G).same.some.symm ≪≫ t.same.some⟩

def strictToGrid : quasi (Globular.source 4) ⟶ weakGrid 4 :=
  inducedQuasi (Multi.realize 4) ≫ into (inducedQuasi (gridInclusion 4))

def gridToStrict : weakGrid 4 ⟶ quasi (Globular.source 4) :=
  incl (inducedQuasi (gridInclusion 4)) ≫ inducedQuasi (truncateGrid 4) ≫ inducedQuasi Multi.choose

theorem strict_grid_pair : Pair strictToGrid gridToStrict :=
  (gridImage 4).compose Multi.globular.localizedComparison.equivalence

theorem corollary_15_2_full :
    Pair (strictToGrid ≫ outOfGrid 4) (intoGrid 4 ≫ gridToStrict) :=
  Joyal.Image.pair_comp strict_grid_pair (Multi.Global.proposition_15_1_full 4).swap

theorem agrees_forward :
    Related (inducedQuasi ((Multi.realize 4).follow (Multi.D 4)))
      (strictToGrid ≫ outOfGrid 4) :=
  compare_through (gridImage 4) _ _

theorem agrees_inverse :
    Related (inducedQuasi ((Multi.Global.forward 4).follow Multi.choose))
      (intoGrid 4 ≫ gridToStrict) :=
  compare_through (gridImage 4) _ _

end
end WeakUnits.Geometry.Localization
