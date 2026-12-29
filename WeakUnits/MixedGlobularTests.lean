module
public import WeakUnits.MixedExtension
public import WeakUnits.OccupiedSummands

@[expose] public section

/-! # Split representable tests for constancy of the zero row on a mixed site -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (KanObject HEquiv SimpIso)
namespace Rect.Mixed
noncomputable section
open Outer (CompleteSegal)
open Prolong (lattice row_injective Segal)
open Prolong.Full (rows Regular Layer AxisComplete)
open Prolong.Full.InnerIndex (lane laneMap rise descend along fetch supply rowIso)
variable {n r : Nat} {C D : Cat} {V : Wide D} {W : Wide C}

open SmallObject Entire
open Entire.Saturation (rep)
open Prolong.Fixed (Globular)
open Pasting (Arrow TrivialFibration)

def origin (n : Nat) : ∀ r, (t : (shape n r).Obj) → (shape n r).hom (shape n r).pt t
  | 0, t => Assembly.Sums.initialPoint n t
  | r+1, t => (Arrow.pick 0,origin n r t.2)

variable {Y : Pre (shape n (r+1))}

def start (t : (shape n r).Obj) :
    (delta (shape n r)).hom (0,(shape n r).pt) (0,t) :=
  (Arrow.ident _,origin n r t)

def stop (t : (shape n r).Obj) :
    (delta (shape n r)).hom (0,t) (0,(shape n r).pt) :=
  (Arrow.ident _,(shape n r).last t)

theorem split (t : (shape n r).Obj) :
    (delta (shape n r)).mul (start t) (stop t) =
      (delta (shape n r)).unit (0,(shape n r).pt) :=
  Prod.ext rfl (((shape n r).unique _).trans ((shape n r).unique _).symm)

def testZero (t : (shape n r).Obj) := Frame.generator (rep (start t))

theorem validZero (k : InjectiveFibrant Y) (l : Globular (rows (C := shape n r) Y))
    (t : (shape n r).Obj) (m : Nat) : TrivialFibration ((testZero t m).inc.into Y) :=
  Frame.valid _ (Entire.Saturation.mono (split t)) k
    ((Tests.split_test (split t) k).mpr (l t)) m

theorem detectsZero (k : InjectiveFibrant Y)
    (l : ∀ (t : (shape n r).Obj) m, Extends (testZero t m).inc Y) :
    Globular (rows (C := shape n r) Y) :=
  fun t => (Tests.split_test (split t) k).mp
    (Frame.criterion _ (Entire.Saturation.mono (split t)) (l t))

end
end Rect.Mixed
end Positive
end WeakUnits.Theta
