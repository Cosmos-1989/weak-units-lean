module
public import WeakUnits.JoinFromSlots
public import WeakUnits.SubdivisionTypes

@[expose] public section

/-! # Factoring both proper subdivision comparisons before realization -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval Stack Strict3 Enriched Boundary Join CutMaps Cube
variable {P : Rules} {Z : Three P} {C : Computad Z}

theorem direct₂ (r : C.Globe₂) (h : r.principal.val.count ≠ 0) :
    Direct (A := flags (Subdivision.ideals ((planeBook P).R r.principal.val)))
      (B := (Column.bases (free P).row r.principal.val).rest) (compare₂ r h) :=
  let a := r.principal.val
  let d : Nondegenerate (Support.thetaSystem 2) C.nerve₂ (x := (topGlobe 2).obj) r :=
    C.grade₂.reduced C.located₂ r h
  let e := PlanarFibre.forget r
  let u := (Fibre.puncture d (e.finite (plane_finite a))).trans e.rest
  (planeOrigin h).direct ((planeBook P).R a) ((planeBook P).listed a) (plane_base_finite a)
    (planeSlots a) (u.trans (planeGrothendieck a).rest)

theorem direct₃ (r : C.Globe₃) (h : r.principal.val.count ≠ 0) :
    Direct (A := flags (Subdivision.ideals ((spaceBook Z).R r.principal.val)))
      (B := (Over.all (strict Z).high.stack r.principal.val).rest) (compare₃ r h) :=
  let a := r.principal.val
  let d : Nondegenerate (Support.thetaSystem 3) C.nerve₃ (x := (topGlobe 3).obj) r :=
    C.grade₃.reduced C.located₃ r h
  let e := SpatialFibre.forget r
  let u := (Fibre.puncture d (e.finite (spatial_finite a))).trans e.rest
  (spaceOrigin h).direct ((spaceBook Z).R a) ((spaceBook Z).listed a) (space_base_finite a)
    (fun x => place_listed x.shape) (u.trans (spaceGrothendieck a).rest)

end WeakUnits.Rewriting.Computad
