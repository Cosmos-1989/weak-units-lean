module
public import WeakUnits.ZeroSourceIso

@[expose] public section

/-! # A discrete relative realization with a strict natural weak comparison -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise)
open Rect.Multi (truncated)
open Labels (ground groundLabel value complete_ground)
open Rezk.Kan
open Ordinary (Relative RelFun)
open Tamsamani.Zero (Bij)
noncomputable section
namespace Ground
variable {A B D : Model 0}

def display : Realized.Chosen 0 := fun A => A.val.discrete .unit

def send (f : Arrow A B) : Transform (display A).obj (display B).obj :=
  Tower.onGround (underlying f)

theorem unit (A : Model 0) : send (Arrow.id A) = Transform.id _ :=
  congrArg Tower.onGround (ident A)

theorem mult (f : Arrow A B) (g : Arrow B D) : send (f.seq g) = (send f).thenMap (send g) :=
  congrArg Tower.onGround (compose f g)

theorem square (f : Arrow A B) : (display A).compare.thenMap (send f) =
    f.send.thenMap (display B).compare :=
  Tower.discrete_natural f.marked .unit

theorem represents (f : Arrow A B) : (display A).Represents (display B) f (send f) :=
  congrArg ((A.val.real .unit).maps (display B).obj).cls
    (congrArg Transform.plain (square f))

theorem detects (f : Arrow A B) :
    Pointwise (send f) ↔ Bij (underlying f) :=
  ((display A).detects (display B) (represents f)).trans (weak f)

def realization : RelFun (source 0) (truncated 0).source where
  obj := Realized.target display
  map := send
  one := unit
  mul := mult
  weak f := ((display _).detects (display _) (represents f)).mpr

def comparison : Ordinary.Change (Globular.realization 0) realization where
  val A := (display A).compare
  weak A := (display A).weak
  natural f := (square f).symm

def assignment : Realized.Assigned display := ⟨@send,unit⟩

theorem labels : Realized.ByLabels assignment :=
  fun {A B} f => ((display A).represents_iff (display B) f _).mp (represents f)

end Ground
end
end WeakUnits.Cells.Native.Globular
