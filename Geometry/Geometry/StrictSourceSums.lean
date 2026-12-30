module
public import Geometry.StrictSourceProducts
public import WeakUnits.StrictSumEquivalences
public import Mathlib.CategoryTheory.Limits.Shapes.Products

@[expose] public section

/-! # Small coproducts of strict recursive models with weak units -/
namespace WeakUnits.Geometry.StrictSums
open CategoryTheory Limits Categories Cells.Native
open Cells.Native.Union.Real
open StrictProducts (Source)
noncomputable section
variable {n : ℕ} {I : Type} (F : I → Source n)
abbrev diagram (i : I) := (F i).val

def sum : Source n := ⟨obj (diagram F)⟩
def ι (i : I) : F i ⟶ sum F := inc (diagram F) i

def fan : Cofan F := Cofan.mk (sum F) (ι F)

def colimitFan : IsColimit (fan F) :=
  Cofan.IsColimit.mk _ (fun s => desc (diagram F) s.inj)
    (fun s => factor (diagram F) s.inj)
    (fun s _ h => Union.Real.ext (diagram F) _ _
      (fun i => (h i).trans (factor _ s.inj i).symm))

theorem small_sums (n : ℕ) : HasCoproducts.{0} (Source n) :=
  hasCoproducts_of_colimit_cofans fan colimitFan

theorem equivalences (G : I → Source n) (v : ∀ i, F i ⟶ G i)
    (h : ∀ i, Categories.weak (Globular.source n) (v i)) :
    Categories.weak (Globular.source n) (X := sum F) (Y := sum G)
      (onArrows (diagram F) (G := diagram G) v) :=
  Union.Real.weak (diagram F) v h

end
end WeakUnits.Geometry.StrictSums
