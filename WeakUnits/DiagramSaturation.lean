module
public import WeakUnits.SimplicialClasses
public import WeakUnits.FoldedRelative

@[expose] public section

/-! # Objectwise detection of precisely the arrows that become invertible -/

namespace WeakUnits.Theta.DiagramClasses
open Site
noncomputable section

open Theta.Positive.Rect.Multi (diagrams)
open Ordinary.Relative (Saturated)
open Pasting.Ho (category cls invertible)

variable {C : Cat} (P : Pre C → Prop)

/-- Evaluation followed by passage to simplicial homotopy classes. -/
def test (i : C.Obj) : Ordinary.Fun (diagrams P).toCategory category where
  obj X := X.val.obj i
  map f := cls (f.val i)
  one _ := rfl
  mul _ _ := rfl

def test_inverts (i : C.Obj) :
    Ordinary.Relative.Inverts (C := diagrams P) (test P i) :=
  Pasting.Ho.inverts (test P i) (fun f h => (invertible (f.val i)).mpr (h i))

theorem saturated : Saturated (diagrams P) :=
  fun f h i => (invertible (f.val i)).mp (h.test (test P i) (test_inverts P i))

end
end WeakUnits.Theta.DiagramClasses
