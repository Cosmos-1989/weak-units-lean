module
public import WeakUnits.ThickenedGlobe

@[expose] public section

/-! # The relative deformation on the diagram of all thickened two-shapes -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat}


namespace Thicken
open Collapse.Wreath

open Fold.Top (three)
variable {X : Pre (theta 3)} {Y : Pre (siteCat 3)} (q : Presents X Y)

theorem at_globe {m} (t : (Y.obj (Fold.large three)).obj m) :
    ((systemOf q).part (peak 2)).has t ↔ (Fold.invertible three q).has t := by
  change ((degeneracy q).val (peak 2)).saturation.has t ↔ _
  rw [at_peak]
  rfl

def globe : Map (Fold.Top.Cells q) ((spaceOf q).obj (peak 2)) where
  app t := ⟨t.val,(at_globe q _).mpr t.property⟩
  natural _ _ := rfl

def changes : Fold.Top.Diagram q where
  space := spaceOf q
  start := face q false
  finish := face q true
  equal w h := faces_low q w h.2
  globe := globe q
  left := Map.ext fun x => congrArg (fun p => Map.app p x.val) (face_at (Y := Y) false)
  right := Map.ext fun x => congrArg (fun p => Map.app p x.val) (face_at (Y := Y) true)

theorem deformation (s : SegalFibrant (Support.thetaSystem 3) X) (k : Fold.Complete three X) :
    Nonempty (changes q).Deformation :=
  (changes q).exists_relative (into q)
    (into_equiv q (complete s (compare_complete s.injective k))) (faces_agree q)

variable {T : Pre (theta 4)} {R : Pre (siteCat 4)} (u : Presents T R) (h : Outer.CompleteSegal T)
include h

theorem complete_cut : Complete (Outer.UnitPaths.Globe.cutLast T) :=
  complete (Outer.UnitPaths.Globe.segal h.fibrant)
    (compare_complete (Fold.Top.cut_fibrant h) (Fold.Top.cut_complete h))

theorem deformation_four : Nonempty (changes u.lower).Deformation :=
  deformation u.lower (Outer.UnitPaths.Globe.segal h.fibrant) (Fold.Top.cut_complete h)

end Thicken

end
end WeakUnits.Theta.Positive.PureSite
