module
public import Geometry.FullChangeRealization
public import Geometry.FullHeightOrders

@[expose] public section

/-! # Theorem 11.2 for the empty extension of each source to the pure four-dimensional site -/

namespace WeakUnits.Geometry
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite Theta.Indexed
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Theta.Positive.PureSite.Term (Closed sections)
open Theta.Positive.PureSite.Extension
open RelativePaths (Result realize_solutions)
namespace FullComparison

variable {A : Fin 2 → Four.{0}} (b : ∀ j, AtThree.FullLabels (A j) R)

variable {T : Pre (theta 4)} (u : Presents T R)
    (k : Outer.CompleteSegal T) (z : Rect.Multi.Top T)
include k z

theorem theorem_11_2 (c : ∀ j, PureRows.Comparison u (b j)) :
    (∀ {O : Type} {E : (objects O).Ends → Type} (a : ∀ j, StrictMap (free₁ E) (A j)),
      Realized (letters₁ E) (height₁ R E) (Extension.endpoints b a)) ∧
    (∀ {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
      (a : ∀ j, StrictMap (free₂ G) (A j)),
      Realized (letters₂ G) (height₂ R G) (Extension.endpoints b a)) ∧
    ∀ {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
      {K : (free (PathCode.paths E).next G).Ends → Type}
      (a : ∀ j, StrictMap (free₃ K) (A j)),
      Realized (letters₃ K) (height₃ R K) (Extension.endpoints b a) := by
  obtain ⟨s,t,r⟩ := Extension.theorem_11_2 b u k z c
  exact ⟨fun a => closed (s a),fun a => closed (t a),fun a => closed (r a)⟩

end FullComparison
end
end WeakUnits.Geometry
