module
public import WeakUnits.JoinHomotopyType
public import WeakUnits.PlanarPasting
public import WeakUnits.SpatialPasting
public import WeakUnits.WordFibre

@[expose] public section

/-! # Lemma 4.2 and Proposition 4.3 for the actual proper subdivision fibres

The comparisons have the direction of the collapse of all noninitial
fibres. The join equivalences also apply to generators. The final
contractibility assertions concern positive-dimensional nongenerators.
-/
namespace WeakUnits.Rewriting
open Theta Site Collapse Interval Stack Strict3 Enriched Boundary Join CutMaps Cube
open Join.Nerves (typeOf induced)
open Pasting (HEquiv)
open Pasting.Fillers (Acyclic)
variable {P : Rules} {Z : Three P}
noncomputable section

def planeJoin (a : Cell P) := Join.sum (flags (Subdivision.ideals ((planeBook P).R a)))
  (Column.bases (free P).row a).rest

def spaceJoin (a : Cell3 Z) := Join.sum (flags (Subdivision.ideals ((spaceBook Z).R a)))
  (Over.all (strict Z).high.stack a).rest

namespace Computad
variable {C : Computad Z}

def compare₂ (r : C.Globe₂) (h : r.principal.val.count ≠ 0) :
    Map (Fibre.proper C.nerve₂ r) (planeJoin r.principal.val) :=
  let a := r.principal.val
  let d : Nondegenerate (Support.thetaSystem 2) C.nerve₂ (x := (topGlobe 2).obj) r :=
    C.grade₂.reduced C.located₂ r h
  let e := PlanarFibre.forget r
  let u := (Fibre.puncture d (e.finite (plane_finite a))).trans e.rest
  (planeOrigin h).collapse ((planeBook P).R a) ((planeBook P).listed a) (plane_base_finite a)
    (planeSlots a) (u.trans (planeGrothendieck a).rest)

theorem join₂ (r : C.Globe₂) (h : r.principal.val.count ≠ 0) :
    HEquiv (induced (compare₂ r h)) :=
  let a := r.principal.val
  let d : Nondegenerate (Support.thetaSystem 2) C.nerve₂ (x := (topGlobe 2).obj) r :=
    C.grade₂.reduced C.located₂ r h
  let e := PlanarFibre.forget r
  let u := (Fibre.puncture d (e.finite (plane_finite a))).trans e.rest
  (planeOrigin h).collapse_equiv ((planeBook P).R a) ((planeBook P).listed a) (plane_base_finite a)
    (planeSlots a) (u.trans (planeGrothendieck a).rest)

def compare₃ (r : C.Globe₃) (h : r.principal.val.count ≠ 0) :
    Map (Fibre.proper C.nerve₃ r) (spaceJoin r.principal.val) :=
  let a := r.principal.val
  let d : Nondegenerate (Support.thetaSystem 3) C.nerve₃ (x := (topGlobe 3).obj) r :=
    C.grade₃.reduced C.located₃ r h
  let e := SpatialFibre.forget r
  let u := (Fibre.puncture d (e.finite (spatial_finite a))).trans e.rest
  (spaceOrigin h).collapse ((spaceBook Z).R a) ((spaceBook Z).listed a) (space_base_finite a)
    (fun x => place_listed x.shape) (u.trans (spaceGrothendieck a).rest)

theorem join₃ (r : C.Globe₃) (h : r.principal.val.count ≠ 0) :
    HEquiv (induced (compare₃ r h)) :=
  let a := r.principal.val
  let d : Nondegenerate (Support.thetaSystem 3) C.nerve₃ (x := (topGlobe 3).obj) r :=
    C.grade₃.reduced C.located₃ r h
  let e := SpatialFibre.forget r
  let u := (Fibre.puncture d (e.finite (spatial_finite a))).trans e.rest
  (spaceOrigin h).collapse_equiv ((spaceBook Z).R a) ((spaceBook Z).listed a) (space_base_finite a)
    (fun x => place_listed x.shape) (u.trans (spaceGrothendieck a).rest)

theorem contractible₂ (r : C.Globe₂)
    (h : ¬ C.boxes.generated.has (x := (topGlobe 2).obj) r) :
    Acyclic (typeOf (Fibre.proper C.nerve₂ r)) :=
  Nerves.conical (C.plane_proper r h).1

theorem contractible₃ (r : C.Globe₃)
    (h : ¬ C.cubes.generated.has (x := (topGlobe 3).obj) r) :
    Acyclic (typeOf (Fibre.proper C.nerve₃ r)) :=
  Nerves.conical (C.spatial_proper r h).1

end Computad

theorem Incidence.contractible₁ {E : Type} {G : Incidence E} (r : G.Globe₁)
    (h : ¬ G.edges.generated.has (x := (topGlobe 1).obj) r) :
    Acyclic (typeOf (Fibre.proper G.nerve₁ r)) :=
  Nerves.conical (G.path_proper r h).1

end
end WeakUnits.Rewriting
