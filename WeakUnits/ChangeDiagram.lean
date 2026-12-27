module
public import WeakUnits.ThirdGlobePaths
public import WeakUnits.SieveHomotopy
public import WeakUnits.CutCompleteness

@[expose] public section

/-! # A relative homotopy on diagrams induces the required homotopy on equivalence three-cells -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Fold
namespace Top
open Collapse.Wreath
open Pasting (Over KanFibration)

variable {X : Pre (theta 3)} {Y : Pre (siteCat 3)} (q : Presents X Y)

def lowerPart (w : (siteCat 2).Obj) := w ≠ (siteCat 2).pt ∧ low 2 w

theorem stable : OnSieve.Stable lowerPart :=
  fun f h => ⟨source_real f h.1,low_pre f h.2 h.1⟩

structure Diagram where
  space : Pre (siteCat 2)
  start : Transform space (Lower.restrict Y)
  finish : Transform space (Lower.restrict Y)
  equal : ∀ w, lowerPart w → start.val w = finish.val w
  globe : Map (Cells q) (space.obj (peak 2))
  left : globe.thenMap (start.val (peak 2)) = endAt three q false
  right : globe.thenMap (finish.val (peak 2)) = endAt three q true

namespace Diagram
variable {q} (D : Diagram q)
abbrev Deformation := OnSieve.Relative lowerPart D.start D.finish

theorem exists_relative {A : Pre (siteCat 2)} (i : Transform A D.space)
    (h : ∀ w, HEquiv (i.val w)) (u : i.thenMap D.start = i.thenMap D.finish) :
    Nonempty D.Deformation :=
  OnSieve.relative lowerPart stable h (Lower.injective q.fibrant) _ _ D.equal u

variable (H : D.Deformation)

def motion : Motion q where
  run x t := (H.hom (peak 2)).run (D.globe.app x) t
  natural u x t := ((H.hom (peak 2)).pre D.globe).natural u x t
  start x := ((H.hom _).start _).trans (congrArg (fun p => Map.app p x) D.left)
  finish x := ((H.hom _).finish _).trans (congrArg (fun p => Map.app p x) D.right)
  fixed := by
    intro m x t
    apply Site.Label.ext
    intro w f l
    have b : lowerPart w := ⟨source_real f (peak_real _),(skeleton f (peak_real _)).mp l⟩
    exact (H.natural f _ t).symm.trans
      ((H.fixed b _ t).trans ((D.start.natural f _).trans
        (congrArg ((Lower.restrict Y).act f).app (congrArg (fun p => Map.app p x) D.left))))

end Diagram

end Top

end Fold

end
end WeakUnits.Theta.Positive.PureSite
