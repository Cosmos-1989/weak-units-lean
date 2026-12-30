module
public import Geometry.DirectThetaPresentation
public import Geometry.FullTargetComparison

@[expose] public section

/-! # Identifying the raw wreath realization inside complete Theta spaces -/
namespace WeakUnits.Geometry.Localization.Wreath
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses)
open Theta.Direct (spaces space_laws space_ids backward)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
open Sites (thetaModels theta_description intrinsic chooseIntrinsic)
open Sites.Presented (thetaInclusion truncateTheta weakTheta thetaImage allTheta)
open SimplicialHo (Pair Related)
open Joyal.Image (into incl Range)
open Cells (Algebraic.source)

/-- Both changes of presentation keep all the objectwise simplicial sets
and their maps. No new fibrant replacement is made at this step. -/
def present (n : ℕ) : RelFun (spaces n) (thetaModels n) :=
  (Theta.Direct.unpack n).follow (theta_description n).write

def extract (n : ℕ) : RelFun (thetaModels n) (spaces n) :=
  (theta_description n).parse.follow (Theta.Direct.pack n)

theorem strict_present (n : ℕ) :
    (present n).follow (extract n) = .identity _ ∧
    (extract n).follow (present n) = .identity _ :=
  ⟨rfl,(theta_description n).right⟩

theorem presentation (n : ℕ) : LocalizedComparison (present n) (extract n) := by
  have h : DiagramInverses (present n) (extract n) := by
    unfold DiagramInverses
    rw [(strict_present n).1,(strict_present n).2]
    exact ⟨fun _ _ => .refl _,.refl _⟩
  exact (compared (Strings.both (h.localize_both (space_laws n)
    (Sites.laws _) (space_ids n) (Sites.identities _)))).localizedComparison

theorem strict_factorization :
    Theta.Direct.forward.follow (present 4) = intrinsic ∧
    (extract 4).follow backward = chooseIntrinsic := ⟨rfl,rfl⟩

/-- The two composites through the independently specified presheaves
agree up to equivalence with the direct maps of localizations. -/
theorem factorization :
    Related (inducedQuasi Theta.Direct.forward ≫ inducedQuasi (present 4))
      (inducedQuasi intrinsic) ∧
    Related (inducedQuasi (extract 4) ≫ inducedQuasi backward)
      (inducedQuasi chooseIntrinsic) :=
  ⟨composeQuasi Theta.Direct.forward (present 4),composeQuasi (extract 4) backward⟩

end
end WeakUnits.Geometry.Localization.Wreath
