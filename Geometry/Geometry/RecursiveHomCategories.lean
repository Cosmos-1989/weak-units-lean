module
public import Geometry.RealizedGlobularHoms
public import Geometry.StrictSourceProducts
public import WeakUnits.FibreDKCriterion

@[expose] public section

/-! # Strict nonunital enrichment in the actual smaller relative category -/
namespace WeakUnits.Geometry.GlobularHoms
open CategoryTheory StrictProducts Cells.Native
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Shift.Homs
noncomputable section
variable {n : ℕ}
/-- The associative law is tested on every generalized triple, using
the specified categorical products. There is no chosen identity. -/
structure Nonunital (n : ℕ) where
  O : Type
  hom : O → O → Source n
  mul : ∀ x y z, obj (hom x y) (hom y z) ⟶ hom x z
  associative : ∀ {x y z t} {A : Source n}
    (f : A ⟶ hom x y) (g : A ⟶ hom y z) (k : A ⟶ hom z t),
    (limitFan _ _).lift (Limits.BinaryFan.mk
      ((limitFan _ _).lift (Limits.BinaryFan.mk f g) ≫ mul x y z) k) ≫ mul x z t =
    (limitFan _ _).lift (Limits.BinaryFan.mk f
      ((limitFan _ _).lift (Limits.BinaryFan.mk g k) ≫ mul y z t)) ≫ mul x y t

variable {C : Type} {e v : ℕ} {T : Cells.Signature C e v} {L : Cells.Layer T}
    {V : Tower v L.next n} {j : e < v} (r : (Tower.step j L V).Recursive)
    (b : e+1+n ≤ v) (a : C)

def enriched : Nonunital n where
  O := L.X a
  hom x y := ⟨H r b x y⟩
  mul x y z := multiply r b x y z
  associative {x y z t A} f g k :=
    associate r b (X := A.val) (x := x) (y := y) (z := z) (l := t) f g k

def recursiveHoms (X : Source (n+1)) : Nonunital n := by
  clear r b a V j L T C e v
  obtain ⟨⟨X,r⟩⟩ := X
  cases X with
  | step j L V => exact enriched r (by omega) PUnit.unit

end
end WeakUnits.Geometry.GlobularHoms
