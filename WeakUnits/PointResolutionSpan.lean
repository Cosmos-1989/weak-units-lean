module
public import WeakUnits.ChangePullbackLeft

@[expose] public section

/-! # A span of trivial fibrations from the resolved pullback to the based path fibre -/
namespace WeakUnits.Pasting.Fillers
variable {X Y Z : Simp} (x : X.obj 0) (p : Map X Y) (u : Map Z Y)

abbrev commonFibre := Fork.obj ((finish x).thenMap p) u

def forgetPath : Map (commonFibre x p u) (Fork.obj p u) :=
  Fork.alongLeft (finish x) p u

def sendPath : Map (commonFibre x p u) (obstruction u (p.app x)) :=
  Fork.alongLeft (transportHead x p) (finish (p.app x)) u

theorem forgetPath_trivial (a : Acyclic X) : TrivialFibration (forgetPath x p u) :=
  Fork.alongLeft_trivial (finish_trivial a x)

theorem sendPath_trivial (k : KanFibration p) : TrivialFibration (sendPath x p u) :=
  Fork.alongLeft_trivial (transport_lifts x p k)

theorem same_projection :
    (forgetPath x p u).thenMap (Fork.last p u) =
      (sendPath x p u).thenMap (Fork.last _ u) := rfl

end WeakUnits.Pasting.Fillers
