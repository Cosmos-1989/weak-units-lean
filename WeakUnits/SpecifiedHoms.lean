module
public import WeakUnits.HomComparison

@[expose] public section

/-! # The induced map of homs at a prescribed target pair -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace DK
open Action (hom atPair pairFor pair_iff)
open Pasting (HEquiv SimpIso Homotopy Homotopic)
open Unital (outer)
open Unital.Repetition (ground)
variable {X Y T : Pre (wreath C)} (f : Transform X Y) {S : Support C}
    {a b c : (ob X).obj 0}

variable {a' b' : (ob Y).obj 0}

def onHomAt (l : sends f a = a') (r : sends f b = b') :
    Transform (hom X a b) (hom Y a' b') where
  val x :=
    { app := fun t => ⟨(f.val (susp x)).app t.val,
        (f.natural (Strings.source x) _).symm.trans
          ((congrArg (points f).app t.property.1).trans
            (((points f).natural (Arrow.drop _) a).trans (congrArg (fun u => (ob Y).constant u _) l))),
        (f.natural (Strings.target x) _).symm.trans
          ((congrArg (points f).app t.property.2).trans
            (((points f).natural (Arrow.drop _) b).trans (congrArg (fun u => (ob Y).constant u _) r)))⟩
      natural := fun u t => Subtype.ext ((f.val _).natural u t.val) }
  natural u t := Subtype.ext (f.natural (up u) t.val)
end DK
end
end Outer

end Positive
end WeakUnits.Theta
