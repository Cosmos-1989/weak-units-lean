module
public import Geometry.DiscreteBoundaryTheorem
public import Geometry.UniformCorollary

@[expose] public section

/-! # Top-dimensional tests for the functors of Corollary 15.2 -/

namespace WeakUnits.Geometry.Localization.Wreath.Tuples
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Localization.Diagrams
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open Theta.Direct (UniversalRealization Presentation backward spaces space_laws space_ids)
open Theta.Direct.Grid
open Theta.Positive.Rect.Direct (models)
open Tamsamani.Recursive.Essential (tupleSets)
open Cells.Algebraic (source)
noncomputable section
open Joyal.Marked (IsLocalization)
open SimplicialHo (Related)

open Theta Theta.Site Theta.Direct.Grid.Fibres
open Tamsamani.Fibres (At atModel Arrow)
open Tamsamani.Recursive.Essential (DK)
open DiscreteBoundary (grid_top Exact)
variable (R : UniversalRealization) {m : ℕ} {A B : source.Obj} {K : Pre (theta m)}

abbrev trace (A : source.Obj) :=
  atModel ((restrictGrid 4).obj (R.object A))

theorem all_homs (f : source.Hom A B) (u : Globes (R.obj A) m K) :
    ∃ d : At (square R f) (trace R A) (trace R B) ((tuples R.functor).map f) u,
      (DK d.map ↔ ∀ t, Pasting.HEquiv (GridBoundary.onGlobe (square R f) u t)) ∧
      (source.weak f → DK d.map) := by
  obtain ⟨d⟩ := Tamsamani.Fibres.at_theta (P := R.object A) (Q := R.object B) (R.map f) u
  exact ⟨d,Tamsamani.Fibres.detect_at _ u d (grid_top _) (grid_top _),
    fun w => d.original.preserves ((tuples R.functor).weak f w)⟩

theorem original_top {K : Pre (theta 0)} (f : source.Hom A B) (u : Globes (R.obj A) 0 K) :
    ∃ d : At (square R f) (trace R A) (trace R B) ((tuples R.functor).map f) u,
      Exact ((square R f).descend u).square d.left d.right d.map ∧
      (source.weak f → Function.Bijective (d.map.app (p := ()) (k := 0))) := by
  obtain ⟨d,h,w⟩ := DiscreteBoundary.theta_arrow (P := R.object A) (Q := R.object B) (R.map f) u
  exact ⟨d,h,fun t => w ((R.detects_map f).mpr t)⟩

theorem cylinder_top {K : Pre (theta 0)} (f : source.Hom A B)
    (u : Globes (Cylinders.model.obj A) 0 K) :
    ∃ d : At (square Cylinders.model f) (trace Cylinders.model A) (trace Cylinders.model B)
        ((tuples Cylinders.functor).map f) u,
      Exact ((square Cylinders.model f).descend u).square d.left d.right d.map ∧
      (source.weak f → Function.Bijective (d.map.app (p := ()) (k := 0))) :=
  original_top Cylinders.model f u

end
end WeakUnits.Geometry.Localization.Wreath.Tuples
