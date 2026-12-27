module
public import Geometry.UniversalDeformation
public import WeakUnits.PureReplacement

@[expose] public section

/-! # Binary restriction and its continuous families, Lemma 12.2 -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Fibrewise

variable {n : ℕ} {T : Pre (theta n)} {Y : Pre (siteCat n)}

/-- Restriction to the union of the core and all lower-dimensional
sections. This includes every binary four-cell product at level i. -/
theorem lemma_12_2 (i : Fin n) (h : SegalFibrant (PureSite.system n) Y) :
    Universal (realize (restrictMap Y (top (PureSite.union (Binary.pos i))))).hom :=
  Fibrewise.universal (Binary.core_extension i h)

theorem binary_replacement (i : Fin n) (h : Outer.CompleteSegal T) :
    Universal (realize (restrictMap (PureSite.model T)
      (top (PureSite.union (Binary.pos i))))).hom :=
  Fibrewise.universal (core_for_replacement h i)

end
end WeakUnits.Geometry
