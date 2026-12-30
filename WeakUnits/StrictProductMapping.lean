module
public import WeakUnits.StrictSourceComparison
public import WeakUnits.ReflectedMappingTests
public import WeakUnits.PresentedConeTests

@[expose] public section

/-! # The enriched universal property of the realized globular product -/
namespace WeakUnits.Cells.Native.Globular.Products
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Tower Tower.Tensor
noncomputable section
variable {n : Nat} {X Y Z W : Model n}
open Rezk.Kan (Invertible)
open Rezk.Kan.Enriched.ViaModels (testCone)
open Pasting (HEquiv SimpIso)
open Pasting.Coordinates (joint)

def splitMaps {C : Cat} (A B D : Pre C) :
    SimpIso (A.maps (B.prod D)) (Theta.times (A.maps B) (A.maps D)) where
  to := joint ((B.fst D).out A) ((B.snd D).out A)
  inv := ⟨fun t => Transform.pair t.1 t.2,fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

abbrev space (X : Model n) := X.val.real PUnit.unit

theorem realized (T X Y : Model n) :
    HEquiv (joint ((first X Y).send.out (space T)) ((second X Y).send.out (space T))) :=
  (Rezk.Kan.Enriched.Reflection.out_equiv (f := arrow X Y) (pointwise X Y)
    ((binary X Y).val.complete _).fibrant.injective
    (Assembly.binary_complete (X.val.complete _) (Y.val.complete _)).fibrant.injective
    (space T)).comp (HEquiv.of_iso (splitMaps (space T) (space X) (space Y)))

def factors (X Y : Model n) : Bool → Model n
  | false => X
  | true => Y

def π (X Y : Model n) : (i : Bool) → Arrow (binary X Y) (factors X Y i)
  | false => first X Y
  | true => second X Y

theorem cone_equiv (T X Y : Model n) :
    Invertible (Rezk.Kan.Enriched.ViaModels.cone
      (C := theta n) (M := (Rect.Multi.truncated n).contains) (A := source n)
      (Y := binary X Y) (I := Bool) (Globular.realization n) (R := factors X Y) (π X Y) T) := by
  let m := fun i => (space T).maps (space (factors X Y i))
  have w := (realized T X Y).comp (HEquiv.of_iso (Assembly.twoIso m).symm)
  have e : Rezk.Kan.Enriched.ViaModels.cone
      (C := theta n) (M := (Rect.Multi.truncated n).contains) (A := source n)
      (Y := binary X Y) (I := Bool) (Globular.realization n) (R := factors X Y) (π X Y) T =
      Rezk.Kan.Basis.asHom ((joint ((first X Y).send.out (space T))
        ((second X Y).send.out (space T))).thenMap (Assembly.twoIso m).inv) :=
    Tamsamani.Hom.ext fun _ => funext fun i => by cases i <;> rfl
  rw [e]
  exact Rezk.Kan.Basis.hom_equiv w

end
end WeakUnits.Cells.Native.Globular.Products
