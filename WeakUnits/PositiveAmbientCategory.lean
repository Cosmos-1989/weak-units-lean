module
public import WeakUnits.LocalizedTargetWords
public import WeakUnits.SimplicialClasses
public import WeakUnits.SmallKanReplacement
public import WeakUnits.DiagramCylinder
public import WeakUnits.PositiveFibrant

@[expose] public section

/-! # Saturation on arbitrary positive diagrams by evaluation and Kan replacement -/
namespace WeakUnits.Theta.Positive.Derived
open Site
open Ordinary (Relative)
open Pasting (HEquiv KanTest)
noncomputable section
variable {C : Cat} {W : Wide C} {P Q R : Space W}
/-- All diagrams on the wide subcategory. The weak arrows are
objectwise Kan–Quillen weak equivalences, even on non-Kan inputs. -/
def all (W : Wide C) : Relative.{1,0} where
  Obj := Space W
  Hom := Mor
  one := Space.id
  mul := Mor.seq
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := ∀ i, KanTest (f.val i)

open Pasting.Ho (category cls invertible inverts)

def test (W : Wide C) (i : C.Obj) : Ordinary.Fun (all W).toCategory category where
  obj P := Pasting.Shape.obj (P.obj i)
  map f := cls (Pasting.Shape.map (f.val i))
  one A := congrArg cls (Pasting.Shape.map_id (A.obj i))
  mul f g := congrArg cls (Pasting.Shape.map_comp (f.val i) (g.val i))

def test_inverts (W : Wide C) (i : C.Obj) :
    Relative.Inverts (C := all W) (test W i) :=
  inverts _ (fun _ h => (invertible _).mpr ((Pasting.Shape.criterion _).mpr (h i)))

theorem saturated (W : Wide C) : Relative.Saturated (all W) :=
  fun _ h i => (Pasting.Shape.criterion _).mp ((invertible _).mp
    (h.test (test W i) (test_inverts W i)))

end
end WeakUnits.Theta.Positive.Derived
