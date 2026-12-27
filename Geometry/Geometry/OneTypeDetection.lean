module
public import Geometry.TopologicalLoops
public import Geometry.RealizedComponents
public import WeakUnits.TransportedLoops

@[expose] public section

/-! # Reflection of nullhomotopy for maps into Kan one-types -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open scoped unitInterval
open Pasting
variable {m n : ℕ} {X Y : Pasting.Simp} {B : TopCat.{0}}

namespace Holonomy

open Pasting.Arc (atEnd Rel fibre)
variable {p : Pasting.Map X Y} {Z : Pasting.Simp} {f : Pasting.Map Z Y}

open Fillers Bar.Diagram.Base
open Theta.Positive.PureSite.Term.Step (Vanishes)

theorem realize_null (h : Vanishes f) : (realize f).hom.Nullhomotopic := by
  obtain ⟨y,w⟩ := h
  have := point_contractible
  have c : (realize ((terminate Z).thenMap (basepoint y))).hom.Nullhomotopic := by
    rw [realize_comp]
    exact ((id_nullhomotopic (space (Pasting.discrete Unit))).comp_left
      (realize (terminate Z)).hom).comp_right (realize (basepoint y)).hom
  obtain ⟨t,u⟩ := c
  exact ⟨t,(realize_homotopic w).trans u⟩

theorem lift_null (k : KanObject Y) (v : OneType Y) (x : Z.obj 0)
    (h : ∀ z, Z.cls x = Z.cls z) (b : NullLoops f x) : Vanishes f := by
  let y := f.app x
  let p := Fork.last (finish y) f
  let u := resting f x
  have r : KanFibration p := MappingPath.right_kan (finish_kan k y)
  have d : Truncated (fibre p (p.app u)).toSimp :=
    Truncated.pull (Over.kan p r x) (MappingPath.first_equiv x) (v y y)
  obtain ⟨s,e⟩ := TrivialFibration.lift_map (FixedByLoops.trivial b r h d) (Pasting.identity _)
  exact ⟨y,(tracks_section (s.thenMap (component u).incl) e).symm⟩

theorem detect (k : KanObject Y) (v : OneType Y) (x : Z.obj 0)
    (h : ∀ z, Z.cls x = Z.cls z) : Vanishes f ↔ ZeroAt f x :=
  ⟨fun w u => Loops.null (realize_null w) u,fun w => lift_null k v x h (null_loops k w)⟩

theorem reflect_null (k : KanObject Y) (v : OneType Y) [PathConnectedSpace (space Z)] :
    Vanishes f ↔ (realize f).hom.Nullhomotopic := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (space Z))
  obtain ⟨n,s,_,_⟩ := simplex_surjective p
  let x := Z.act (Arrow.pick 0) s
  have a (z : Z.obj 0) : Z.cls x = Z.cls z :=
    ComponentsOfSpace.joined_iff.mp (PathConnectedSpace.joined _ _)
  exact ⟨realize_null,fun h => (detect k v x a).mpr (fun u => Loops.null h u)⟩

end Holonomy

end
end WeakUnits.Geometry
