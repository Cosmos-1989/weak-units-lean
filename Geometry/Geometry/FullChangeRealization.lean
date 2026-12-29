module
public import Geometry.RealizedPathChange

@[expose] public section

/-! # Continuous extension after changing the two-dimensional generators -/

namespace WeakUnits.Geometry
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite Theta.Indexed
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Theta.Positive.PureSite.Term (Closed sections)
open Theta.Positive.PureSite.Extension
open RelativePaths (Result realize_solutions)
namespace FullComparison

open Pasting.Arc (atEnd Joins)
open Domains (onPart)
variable {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    {R : Pre (siteCat 4)} (a b : StrictInput G R)

theorem lemma_11_1 {T : Pre (theta 4)} (u : Presents T R)
    (k : Outer.CompleteSegal T) (z : Rect.Multi.Top T)
    (l : PureRows.Comparison u a.label) (r : PureRows.Comparison u b.label)
    (t : a.Assignment) (s : b.Assignment) (m : a.equivalent t)
    {D : Part (nerve₄ (free₂ G))} (i : Below (core R G) D)
    {g h : (Theta.Site.space (core R G) R).obj 1}
    (e : onPart (core R G) (fourScene a) = atEnd g 0)
    (f : onPart (core R G) (fourScene b) = atEnd g 1)
    (same : (select R (old R G)).app g = (select R (old R G)).app h)
    (w : Joins (select R i) h (onPart D (fourScene (a.replace t)))
      (onPart D (fourScene (b.replace s)))) :
    RelativePaths.ContinuousSolution (select R i)
      (fun j => if j = 0 then onPart D (fourScene a) else onPart D (fourScene b)) g :=
  joins_continuous (Extension.lemma_11_1 a b u k z l r t s m i e f same w)

end FullComparison
end
end WeakUnits.Geometry
