module
public import Geometry.FreeContinuousObstructions

@[expose] public section

/-! # The track of a vertex in a realized homotopy is exactly its labelled edge -/
namespace WeakUnits.Geometry.Tracks
open CategoryTheory Opposite SSet Convexity
open scoped Simplicial unitInterval
open Pasting
open Pasting.Arc (atEnd)
noncomputable section
variable {X Y : Pasting.Simp} {f g : Pasting.Map X Y} (H : Pasting.Homotopy f g)

def edge (x : X.obj 0) : Y.obj 1 :=
  H.run (X.constant x 1) (Arrow.ident 1)

theorem first (x : X.obj 0) : atEnd (edge H x) 0 = f.app x := by
  unfold edge atEnd
  rw [← H.natural,show X.act (Cylinder.const 0 0) (X.constant x 1) = x from Arc.constant x 0]
  exact H.start x

theorem last (x : X.obj 0) : atEnd (edge H x) 1 = g.app x := by
  unfold edge atEnd
  rw [← H.natural,show X.act (Cylinder.const 1 0) (X.constant x 1) = x from Arc.constant x 1]
  exact H.finish x

theorem vertex_track (x : X.obj 0) (t : I) :
    tracks H (vertex X x) t = Holonomy.segment (edge H x) t := by
  let w := StdSimplex.homeomorphI.symm t
  exact at_grid H x (StdSimplex.single 0) t
    (simplexHom (Arrow.drop 1)) (𝟙 ⦋1⦌) w (StdSimplex.map_const w 0) (StdSimplex.map_id w)

theorem degenerate {n : ℕ} (x : X.obj 0) (w : Point n) :
    atSimplex X (X.constant x n) w = vertex X x := by
  rw [show X.constant x n = X.act (Arrow.drop n) x from rfl,atSimplex_act,
    show StdSimplex.map (simplexHom (Arrow.drop n)) w =
      StdSimplex.single 0 from StdSimplex.map_const w 0]
  rfl

theorem constant_value (f : Pasting.Map X Y) (y : Y.obj 0)
    (a : ∀ {n} (s : X.obj n), f.app s = Y.constant y n) (z : space X) :
    realize f z = vertex Y y := by
  obtain ⟨_,s,w,rfl⟩ := simplex_surjective z
  rw [atSimplex_map,a,degenerate]

end
end WeakUnits.Geometry.Tracks
