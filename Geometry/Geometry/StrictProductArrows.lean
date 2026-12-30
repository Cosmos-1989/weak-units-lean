module
public import Geometry.LocalizedMappingCones
public import Geometry.TerminalWalkingPoint
public import WeakUnits.StrictProductLocalization
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan

@[expose] public section

/-! # Products in the arrow spaces of the localization of strict four-categories -/
namespace WeakUnits.Geometry.Localization.StrictProducts
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial WeakUnits.Geometry.Strings
noncomputable section
open Rezk.Kan Cells.Native
open Cells.Native.Globular.Products
open Theta.Positive (Theory)
open Outer
open SegalFibre (Detected detect)
open Limits
variable (T X Y : Globular.Model 4)
abbrev outgoing := fun i => MG.maps (Globular.identities 4) T (factors X Y i)

def intoProduct : HomSpace (C := Globular.source 4) T (binary X Y) ⟶
    Arrows.family (outgoing T X Y) :=
  Large.induced (Enriched.ViaModels.testCone (A := Globular.source 4)
    (Y := binary X Y) (I := Bool) (Globular.identities 4) (R := factors X Y) (π X Y) T)

theorem projection (i : Bool) :
    intoProduct T X Y ≫ Arrows.coord (outgoing T X Y) i =
      Large.induced (MG.after (Globular.identities 4) (y := binary X Y)
        (z := factors X Y i) T (π X Y i)) := rfl

theorem localized_product : Detected (intoProduct T X Y) :=
  detect (Globular.Products.localized T X Y (Enrichment.presents (Theory.truncated 4)))

def cone : BinaryFan (HomSpace (C := Globular.source 4) T X)
    (HomSpace (C := Globular.source 4) T Y) :=
  BinaryFan.mk (Arrows.coord (outgoing T X Y) false) (Arrows.coord (outgoing T X Y) true)

def universal : IsLimit (cone T X Y) :=
  BinaryFan.isLimitMk
    (fun c => Arrows.gather (outgoing T X Y) (fun i => match i with
      | false => c.fst
      | true => c.snd))
    (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h k => Arrows.ext _ (fun i => by cases i; exact h; exact k))

end
end WeakUnits.Geometry.Localization.StrictProducts
