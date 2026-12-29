module
public import Geometry.GridModelTheorem

@[expose] public section

/-! # Comparing the full Θ and grid model categories after localization -/
namespace WeakUnits.Geometry.Multi.Global
open CategoryTheory Opposite Limits HomotopicalAlgebra
open Theta.Positive.Rect (product)
open Sites (Presented)
noncomputable section
variable {n : ℕ} {F G H : Diagrams n} (P : Presented (product n))
namespace Models
open Ordinary (Relative RelFun DiagramInverses Change Zigzag)
open ObjectProperty (homMk)
open WeakUnits.Geometry.Localization (Comparison compared LocalizedComparison Independent)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Sites.Presented
open Sites.Presented (topTheta)

abbrev fromThetaModel (n : ℕ) :=
  ((topTheta n).toModels.follow (Multi.fromTheta n)).follow (includeFibrant n)

abbrev toThetaModel (n : ℕ) :=
  ((replace n).follow (Multi.toTheta n)).follow (topTheta n).forget

theorem diagrams (n : ℕ) : DiagramInverses (fromThetaModel n) (toThetaModel n) :=
  ((topTheta n).forward.comp (Multi.from_to n)).comp (inverse n)

theorem model_comparison (n : ℕ) : Comparison (fromThetaModel n) (toThetaModel n) :=
  compared (Strings.both ((diagrams n).localize_both (topTheta n).weak_laws (laws n)
    (topTheta n).ids (ids n)))

theorem reverse_inclusion (n : ℕ) : DiagramInverses (replace n) (includeFibrant n) :=
  ⟨fun _ u => (Zigzag.step (intoReplacement n)).pre u,.step (betweenModels n)⟩

theorem back_inverses (n : ℕ) : DiagramInverses (back n) (discrete n) := by
  have w := (reverse_inclusion n).comp (D_inverse n)
  have e := Zigzag.rev (Zigzag.step (change n))
  exact ⟨fun I u => .join (w.1 I u) (e.pre (u.follow (back n))),
    .join w.2 (e.post (back n))⟩

end Models
end
end WeakUnits.Geometry.Multi.Global
