module
public import Geometry.OrdinaryCategories
public import WeakUnits.StrictNonunitalSums
public import Mathlib.CategoryTheory.Limits.Shapes.Products

@[expose] public section

/-! # Small coproducts before imposing the weak-unit conditions -/
namespace WeakUnits.Geometry.Disjoint
open CategoryTheory Limits Categories Cells.Native
open Cells.Native.Union.Raw
noncomputable section
variable {n : ℕ} {I : Type}
abbrev Raw (n : ℕ) := Object (base n)
variable (X : I → Raw n)
def rawObj : Raw n := ⟨sum (fun i => (X i).val)⟩

def rawInc (i : I) : X i ⟶ rawObj X := ι (fun k => (X k).val) i

def rawCofan : Cofan X := Cofan.mk (rawObj X) (rawInc X)

def rawColimit : IsColimit (rawCofan X) :=
  Cofan.IsColimit.mk _ (fun s => desc (fun i => (X i).val) s.inj)
    (fun s => factor (fun i => (X i).val) s.inj)
    (fun s _ h => Union.Raw.ext (fun i => (X i).val) _ _
      (fun i => (h i).trans (factor _ s.inj i).symm))

theorem raw_sums (n : ℕ) : HasCoproducts.{0} (Raw n) :=
  hasCoproducts_of_colimit_cofans rawCofan rawColimit

end
end WeakUnits.Geometry.Disjoint
