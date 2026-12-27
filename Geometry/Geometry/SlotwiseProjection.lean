module
public import Geometry.IntrinsicBases
public import WeakUnits.FreeBlockMaps

@[expose] public section

/-! # The Grothendieck projection computes the actual composites -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}

open Rewriting Labelled
namespace Universal
variable (X : FreeTower)

open Theta (Fibre)

namespace Planes
variable (x : X.Arrow₂)

/-- The projection preserves the lower layout and replaces each top
string by its composite, leaving an empty string empty. -/
theorem projected (p : All X x) (q : Base X x) :
    (Rewriting.planeAssembly (X.read₂ x).principal.val).Collapsed
      (Rewriting.Computad.PlanarFibre.erase (X.interpret₂ p.data)).columns
      (Rewriting.Computad.PlanarFibre.erase (X.interpret₂ q.obj.data)).columns ↔
      q = ((intrinsic X x).functor ⋙ Grothendieck.forget (chains X x)).obj p := by
  rw [intrinsic_projection]
  refine (X.slotwise₂ _ _).trans ⟨?_,fun e => congrArg (fun b : Base X x => b.obj.data) e⟩
  intro e
  exact ObjectProperty.FullSubcategory.ext (congrArg Labelled.mk e)

end Planes

namespace Volumes
variable (x : X.Arrow₃)

/-- The projection preserves the lower layout and replaces each top
string by its composite, leaving an empty string empty. -/
theorem projected (p : All X x) (q : Base X x) :
    (Rewriting.spaceAssembly (X.read₃ x).principal.val).Collapsed
      (Rewriting.Computad.SpatialFibre.erase (X.interpret₃ p.data)).columns
      (Rewriting.Computad.SpatialFibre.erase (X.interpret₃ q.obj.data)).columns ↔
      q = ((intrinsic X x).functor ⋙ Grothendieck.forget (chains X x)).obj p := by
  rw [intrinsic_projection]
  refine (X.slotwise₃ _ _).trans ⟨?_,fun e => congrArg (fun b : Base X x => b.obj.data) e⟩
  intro e
  exact ObjectProperty.FullSubcategory.ext (congrArg Labelled.mk e)

end Volumes

end Universal

end
end WeakUnits.Geometry.Subdivision
