module
public import WeakUnits.FaceCoherentCones
public import WeakUnits.SegalPasting

@[expose] public section

/-! # Passage from the cores to the representables inside the homotopy colimit -/
namespace WeakUnits.Theta.Support
open Site Ordinary Bar
open Pasting (Simp Map Arrow)
noncomputable section
namespace Boundary
variable {C : Cat} {S : Support C} {x y z : C.Obj}

variable (ng : ¬ S.globe z)
open Pasting (TrivialFibration)
open Positive.Entire.Segal (onFull on_part)

def includeCore (p : Face S z) : Site.NatMap (sections (faceCores ng) p)
    (sections (allFaces S z) p) :=
  ⟨fun a => ⟨a.val,trivial⟩,fun _ _ => rfl⟩

def extendFace (x : C.Obj) :
    Ordinary.Fun (elements (faceCores ng) x) (elements (allFaces S z) x) where
  obj p := ⟨p.1,(includeCore ng p.1).app p.2⟩
  map f := by
    have h := congrArg Subtype.val f.property
    exact ⟨f.val,Subtype.ext h⟩
  one _ := Subtype.ext rfl
  mul _ _ := Subtype.ext rfl

def barMap : Transform (hocolim (faceCores ng)) (hocolim (allFaces S z)) where
  val x := ⟨fun p => p.post (extendFace ng x),fun _ _ => rfl⟩
  natural _ _ := rfl

def restrictCores (T : Pre C) :
    Bar.Diagram.NatMap (coeff (allFaces S z) T) (coeff (faceCores ng) T) where
  val p := (includeCore ng p).const.into T
  natural _ _ := rfl

theorem compatible (T : Pre C) :
    (barMap ng).into T =
      ((comparison (allFaces S z) T).to.thenMap (restrictCores ng T).onLimit).thenMap
        (comparison (faceCores ng) T).inv := by
  apply Pasting.Map.ext
  intro n a
  exact (write_read (faceCores ng) (((barMap ng).into T).app a)).symm

theorem on_chain {T : Pre C} (k : SegalFibrant S T) (p : Face S z) :
    TrivialFibration ((restrictCores ng T).val p) :=
  TrivialFibration.seq (onFull (yo p.src) T).symm.trivial
    ((on_part _ T).mpr (k.core p.src))

theorem on_bar {T : Pre C} (k : SegalFibrant S T) :
    TrivialFibration ((barMap ng).into T) := by
  rw [compatible]
  exact TrivialFibration.seq
    (TrivialFibration.seq (comparison _ _).trivial
      ((restrictCores ng T).trivial (on_chain ng k))) (comparison _ _).symm.trivial

end Boundary
end
end WeakUnits.Theta.Support
