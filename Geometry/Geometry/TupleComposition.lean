module
public import Geometry.PrismOnTuples

@[expose] public section

/-! # Composition on fixed tuples with explicit endpoint identifications -/

namespace WeakUnits.Geometry.Rectangular
open CategoryTheory Opposite Tamsamani Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan hiding cut
open Joyal.Alternating (cut cut_id cut_comp cut_map)
open Ho (horizontal horizontalMap)
open SimplicialHo (Categorical Inverses Related)
open MonoidalCategory MonoidalClosed
variable {m n k l : ℕ} {A B : Space.{1} 1} {X Y Z : SSet.{1}}

open SegalFibre (strings)
open MG (endsOf)
open SSet (π₀ Edge mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
variable {a b : X _⦋0⦌}
open Large (encode decode)
open Joyal.Prism (endAt)
variable {x : Vertices X m} {y : Vertices Y m} {p q : X ⟶ Y}

variable {z : Vertices Z m}

theorem images_comp {f : X ⟶ Y} {g : Y ⟶ Z} (e : images f x = y) (d : images g y = z) :
    images (f ≫ g) x = z := by
  subst y z
  rfl

theorem sendMaps_comp (f : X ⟶ Y) (g : Y ⟶ Z) (e : images f x = y) (d : images g y = z) :
    sendMaps f x y e ≫ sendMaps g y z d =
      sendMaps (f ≫ g) x z (images_comp e d) := by
  subst y z
  exact (applyMap_comp f g x).symm

theorem sendMaps_eq {f g : X ⟶ Y} (u : f = g) (e : images f x = y) (d : images g x = y) :
    sendMaps f x y e = sendMaps g x y d := by
  subst g
  rfl

end
end WeakUnits.Geometry.Rectangular
