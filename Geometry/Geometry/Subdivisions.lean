module
public import Geometry.Realization
public import WeakUnits.SubdivisionJoin

@[expose] public section

/-! # The join formula and the proper subdivision spaces of the free computad -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open SSet Convexity
open scoped BigOperators

open Theta Site Collapse Rewriting WeakUnits.Interval Stack Strict3 Cube Join Nerves CutMaps
variable {P : Rules} {Z : Three P} {C : Computad Z}

/-- The realization of the simplicial join includes its two end faces. -/
abbrev joinSpace (A B : Thin) :=
  space (Nerves.join (Nerves.simp A) (Nerves.simp B))

def joined {A B I : Thin} (f : CutMaps.Map I (Join.sum A B))
    (h : Pasting.HEquiv (Nerves.comparison f)) :
    ContinuousMap.HomotopyEquiv (realization I) (joinSpace A B) :=
  before_replacement (f := (Nerves.map f).thenMap (Nerves.joinIso A B).to) h

theorem joined_forward {A B I : Thin} (f : CutMaps.Map I (Join.sum A B))
    (h : Pasting.HEquiv (Nerves.comparison f)) :
    (joined f h).toFun =
      (realize ((Nerves.map f).thenMap (Nerves.joinIso A B).to)).hom := rfl

def homeo {X Y : Pasting.Simp} (e : Pasting.SimpIso X Y) : space X ≃ₜ space Y :=
  TopCat.homeoOfIso (SSet.toTop.mapIso {
    hom := arrow e.to
    inv := arrow e.inv
    hom_inv_id := by ext n x; exact e.left x
    inv_hom_id := by ext n x; exact e.right x
  })

/-- Empty categories act as units even before taking homotopy types. -/
def emptyLeft {A B : Thin} (e : A.Obj → False) : joinSpace A B ≃ₜ realization B :=
  homeo (Nerves.emptyLeft B e)

def emptyRight {A B : Thin} (e : B.Obj → False) : joinSpace A B ≃ₜ realization A :=
  homeo (Nerves.emptyRight A e)

/-- Lemma 4.2 for the ordinary nerves, including generators. -/
def lemma_4_2_planar (r : C.Globe₂) (h : r.principal.val.count ≠ 0) :
    ContinuousMap.HomotopyEquiv (realization (Fibre.proper C.nerve₂ r))
      (joinSpace (flags (Subdivision.ideals ((planeBook P).R r.principal.val)))
        (Column.bases (free P).row r.principal.val).rest) :=
  joined (Computad.compare₂ r h) (Computad.planar_join r h)

def lemma_4_2_spatial (r : C.Globe₃) (h : r.principal.val.count ≠ 0) :
    ContinuousMap.HomotopyEquiv (realization (Fibre.proper C.nerve₃ r))
      (joinSpace (flags (Subdivision.ideals ((spaceBook Z).R r.principal.val)))
        (Over.all (strict Z).high.stack r.principal.val).rest) :=
  joined (Computad.compare₃ r h) (Computad.spatial_join r h)

/-- Proposition 4.3 for paths, planar arrows and spatial arrows. -/
theorem proposition_4_3_path {E : Type} {G : Incidence E} (r : G.Globe₁)
    (h : ¬ G.edges.generated.has (x := (topGlobe 1).obj) r) :
    ContractibleSpace (realization (Fibre.proper G.nerve₁ r)) :=
  realized_contractible (Incidence.contractible₁ r h)

theorem proposition_4_3_planar (r : C.Globe₂)
    (h : ¬ C.boxes.generated.has (x := (topGlobe 2).obj) r) :
    ContractibleSpace (realization (Fibre.proper C.nerve₂ r)) :=
  realized_contractible (Computad.contractible₂ r h)

theorem proposition_4_3_spatial (r : C.Globe₃)
    (h : ¬ C.cubes.generated.has (x := (topGlobe 3).obj) r) :
    ContractibleSpace (realization (Fibre.proper C.nerve₃ r)) :=
  realized_contractible (Computad.contractible₃ r h)

end
end WeakUnits.Geometry
