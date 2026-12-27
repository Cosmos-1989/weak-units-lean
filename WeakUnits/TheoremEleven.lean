module
public import WeakUnits.PureFibreTests
public import WeakUnits.StrictPathFamilies

@[expose] public section

/-! # Relative comparison of a pair of pure labellings -/

namespace WeakUnits.Theta.Indexed
open Site Positive Positive.PureSite
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource
open Cells.Plane Cells.Plane.Comparison View
noncomputable section
variable {T : Pre (theta 4)} {R : Pre (siteCat 4)} {A : Fin 2 → Four.{0}}
    (b : ∀ j, AtThree.FullLabels (A j) R)

abbrev RelativePaths : Prop :=
    (∀ {O : Type} {E : (objects O).Ends → Type} (a : ∀ j, StrictMap (free₁ E) (A j)),
      (letters₁ E).Comparison (ends₁ b a)) ∧
    (∀ {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
      (a : ∀ j, StrictMap (free₂ G) (A j)), (letters₂ G).Comparison (ends₂ b a)) ∧
    (∀ {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
      {K : (free (PathCode.paths E).next G).Ends → Type}
      (a : ∀ j, StrictMap (free₃ K) (A j)), (letters₃ K).Comparison (ends₃ b a))

/-- Theorem 11.2 for the same two labelled targets in all three
degrees. The `whole` and `family` fields give an extending edge and
a contraction of the space of all extensions. The other two fields
also allow a prescribed comparison on any smaller closed family. -/
theorem theorem_11_2 (u : Presents T R) (k : Outer.CompleteSegal T) (z : Rect.Multi.Top T)
    (c : ∀ j, ComponentComparison (b j)) : RelativePaths b :=
  ⟨fun a => strict_one b u k z a,
    fun a => strict_two b u k z a (fun j => (c j).coverage),
    fun a => strict_three b u k z a⟩

end
end WeakUnits.Theta.Indexed
