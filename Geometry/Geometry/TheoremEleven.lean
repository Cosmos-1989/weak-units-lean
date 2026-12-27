module
public import Geometry.ClosedFamilies
public import WeakUnits.ComparisonConsequences

@[expose] public section

/-! # The relative comparison on geometric realizations -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive Theta.Positive.PureSite Theta.Indexed
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource
open Cells.Plane Cells.Plane.Comparison
open RelativePaths (ClosedFamilies StableFamilies)

open Theta.Indexed.PureRows
variable {T : Pre (theta 4)} {R : Pre (siteCat 4)} {A : Fin 2 → Four.{0}}
    (u : Presents T R) (k : Outer.CompleteSegal T) (z : Rect.Multi.Top T)
    (b : ∀ j, AtThree.FullLabels (A j) R)

include k z in
/-- For every prescribed comparison on the generators the space of
extensions is contractible. The fixed-endpoint restriction admits a
strong deformation over its base, also after postcomposition on mapping
spaces with an arbitrary parameter. -/
theorem theorem_11_2 (c : ∀ j, PureRows.Comparison u (b j)) :
    (∀ {O : Type} {E : (objects O).Ends → Type} (a : ∀ j, StrictMap (free₁ E) (A j)),
      ClosedFamilies (letters₁ E) (ends₁ b a)) ∧
    (∀ {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
      (a : ∀ j, StrictMap (free₂ G) (A j)), ClosedFamilies (letters₂ G) (ends₂ b a)) ∧
    (∀ {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
      {K : (free (PathCode.paths E).next G).Ends → Type}
      (a : ∀ j, StrictMap (free₃ K) (A j)), ClosedFamilies (letters₃ K) (ends₃ b a)) := by
  obtain ⟨a,d,e⟩ := comparison_paths u k z b c
  exact ⟨fun t => RelativePaths.closed (a t),fun t => RelativePaths.closed (d t),
    fun t => RelativePaths.closed (e t)⟩

end
end WeakUnits.Geometry
