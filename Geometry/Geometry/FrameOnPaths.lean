module
public import Geometry.TaggedCharts

@[expose] public section

/-! # Continuous coordinates at vertices and along arbitrary paths in the total space -/
namespace WeakUnits.Geometry.Holonomy
open CategoryTheory Opposite SSet Convexity
open scoped Simplicial unitInterval
open Pasting
open Pasting.Arc (atEnd)
noncomputable section
namespace Frames
open Tagged
variable {T : Type} {m n : ℕ} {X Y : Pasting.Simp} {p : Pasting.Map X Y}
  (k : KanFibration p) {c : Y.components} (d : Frames p c T)

theorem vertex_value (x : X.obj 0) :
    d.coordinates k (vertex X x) = send (mark 1,⟨d.tag x⟩) := by
  rw [vertex,d.formula]
  change send (chart _ (StdSimplex.single 0),⟨d.tag (X.act (Arrow.pick 0) x)⟩) = _
  rw [chart_vertex,Cocycle.initial,show X.act (Arrow.pick 0) x = x from X.constant_zero x]

theorem over_detector (x : space X) :
    Tagged.forget (d.coordinates k x) = (d.cocycle k).detector (realize p x) := by
  obtain ⟨_,s,w,rfl⟩ := simplex_surjective x
  rw [atSimplex_map,d.formula,Cocycle.formula]
  rfl

theorem along_path {x y : X.obj 0} {g : GroupOf T} (q : Path (vertex X x) (vertex X y))
    (r : Path (mark 1) (mark g))
    (h : ∀ t, (d.cocycle k).detector (realize p (q t)) = proj (r t)) :
    d.tag x = g (d.tag y) := by
  apply path_tags ((d.coordinates k).comp q.toContinuousMap) r
  · exact fun t => (d.over_detector k (q t)).trans (h t)
  · exact (congrArg (d.coordinates k) q.source).trans (d.vertex_value k x)
  · exact (congrArg (d.coordinates k) q.target).trans (d.vertex_value k y)

end Frames
end
end WeakUnits.Geometry.Holonomy
