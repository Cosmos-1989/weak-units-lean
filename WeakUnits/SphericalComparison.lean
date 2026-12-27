module
public import WeakUnits.BasedSpheres
public import WeakUnits.NerveVerticalEquivalence

@[expose] public section

/-! # All basepoints and all sphere degrees on the three classifying diagrams -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}

variable {X Y : Space.{1} 1} {f : Hom X Y}

def OnSpheres (f : Hom X Y) : Prop :=
  ∀ (k : Nat) (x : (layer X k).pt () 0) (n : Nat),
    Function.Injective (Sphere.map (levelMap f k) x n) ∧
    Function.Surjective (Sphere.map (levelMap f k) x n)

theorem Resolved.spheres (s : Resolved f) : OnSpheres f :=
  fun k => Sphere.bijective (s.degree k)

open Rewriting.Construction.Tower.Replacement
open Theta.Positive.Rect.Multi (realizeFour)
open Tamsamani.Coordinates.Completion (toTam)

theorem realization_spheres : OnSpheres (nerveMap realizationFunctor) :=
  realization_resolved.spheres

theorem four_spheres : OnSpheres (nerveMap realizeFour) :=
  four_resolved.spheres

theorem tam_spheres : OnSpheres (nerveMap toTam) :=
  tam_resolved.spheres

end
end WeakUnits.Rezk.Kan
