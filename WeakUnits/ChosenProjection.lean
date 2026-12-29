module
public import WeakUnits.ChosenDeformation

@[expose] public section

/-! # Equivalence of the projection before inverting strict weak equivalences -/
namespace WeakUnits.Cells.Native.Globular.Replacement
open Theta Theta.Site Theta.Positive
open Rect.Multi (truncated)
open Rezk.Kan
open Tamsamani Transfer
open Ordinary (Relative RelFun Change)
noncomputable section
variable {n m k l : Nat} {A B D : Model n}

namespace Chosen

variable (R : Choice n)

def deformation (m : Nat) :
    Tamsamani.Hom (cylinder (layer (strings R) m)) (layer (strings R) m) where
  app x := run R x.2 (Coordinates.ordinal x.1)
  nat _ s x := run_natural R s x.2 (Coordinates.ordinal x.1)

theorem rows (m : Nat) : Invertible (Rows.level (forgetAll R) m) := by
  refine ⟨sectionMap R m,Homotopic.symm ?_,?_⟩
  · exact .of_edge (deformation R m)
      (Tamsamani.Hom.ext fun x => run_start R x)
      (Tamsamani.Hom.ext fun x => run_finish R x)
  rw [split]
  exact .refl _

theorem mapping {Z : Tamsamani.Space.{1} 1} (h : Fibrant Z) :
    Invertible (Rezk.Kan.restrict (forgetAll R) Z) :=
  layerwise_restrict (rows R) h

theorem completed : Invertible (CSS.map (forgetAll R)) :=
  (CSS.complete_iff _).mpr fun d => mapping R d.fibrant

end Chosen
end
end WeakUnits.Cells.Native.Globular.Replacement
