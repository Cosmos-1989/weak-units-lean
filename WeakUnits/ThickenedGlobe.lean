module
public import WeakUnits.ThickeningCompleteness

@[expose] public section

/-! # The thickened two-globe is the three-globe with its ordinary faces -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat}


namespace Thicken
open Collapse.Wreath

open Fold.Top (three)
variable {X : Pre (theta 3)} {Y : Pre (siteCat 3)} (q : Presents X Y)

open Outer.UnitPaths.Globe (rise)

theorem face_at_peak (i) : (front i 2).val (topGlobe 2).obj = three.faces.face i := by
  change (front i 1).lifted (susp (topGlobe 1).obj) = rise (rise ((Disks.pair 1 0).faces.face i))
  rw [suspended]
  exact congrArg rise (suspended (front i 0) (topGlobe 0).obj)

theorem shrink_at_peak : (shrink 2).val (topGlobe 2).obj = three.down := by
  change (shrink 1).lifted (susp (topGlobe 1).obj) = rise (rise (Disks.pair 1 0).down)
  rw [suspended]
  exact congrArg rise (suspended (shrink 0) (topGlobe 0).obj)

theorem at_peak : (degeneracy q).val (peak 2) = Fold.image three q :=
  congrArg (fun f => (X.act f).thenMap (q.compare.val (Fold.large three))) shrink_at_peak

theorem face_at (i) :
    (depart Y i).val (peak 2) = Y.act (Fold.face three i) :=
  congrArg (fun f : (siteCat 3).hom (Fold.small three) (Fold.large three) => Y.act f)
    (Subtype.ext (face_at_peak i))

theorem compare_complete (k : InjectiveFibrant X) (s : Fold.Complete three X) : AtGlobe X := by
  unfold AtGlobe
  rw [shrink_at_peak]
  exact Fold.before three k s

end Thicken

end
end WeakUnits.Theta.Positive.PureSite
