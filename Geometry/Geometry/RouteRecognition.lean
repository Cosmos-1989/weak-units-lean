module
public import Geometry.RealizedComponents
public import WeakUnits.RouteComponents

@[expose] public section

/-! # Recovery of zigzags from continuous paths in a classifying space -/
namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open IntegralPath Obstruction
variable {J : Ordinary.Category.{0,0}} {a b : J.Obj}

theorem joined_points :
    Joined (point a) (point b) ↔ Nonempty (Route J.Hom a b) :=
  ComponentsOfSpace.joined_iff.trans Bar.RouteComponents.equal_iff

theorem nerve_has_point :
    Nonempty (space (Bar.nerve J)) ↔ Nonempty J.Obj := by
  refine ⟨fun ⟨y⟩ => ?_,fun ⟨a⟩ => ⟨point a⟩⟩
  obtain ⟨n,s,p,rfl⟩ := simplex_surjective y
  exact ⟨s.obj 0 (Nat.zero_le _)⟩

theorem connected_nerve_iff :
    PathConnectedSpace (space (Bar.nerve J)) ↔ ∃ a, Obstruction.Connected J.Hom a := by
  refine ⟨fun h => ?_,connected_nerve⟩
  obtain ⟨a⟩ := (nerve_has_point (J := J)).mp h.nonempty
  exact ⟨a,fun b => joined_points.mp (PathConnectedSpace.joined (point a) (point b))⟩

end
end WeakUnits.Geometry
