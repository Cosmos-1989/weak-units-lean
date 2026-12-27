module
public import Geometry.GeometricPartitions
public import Geometry.FunctorRealization

@[expose] public section

/-! # Proper subdivisions of free computad arrows -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}

open Theta Collapse Rewriting WeakUnits.Interval Stack Strict3 Cube
open Labelled
variable {P : Rules} {Z : Three P} {C : Computad Z}

open WeakUnits.Join CutMaps

theorem proposition_4_3_path {E : Type} {G : Incidence E} (r : G.Globe₁)
    (h : ¬ G.edges.generated.has (x := (topGlobe 1).obj) r) :
    ContractibleSpace (classifying (Punctured G.nerve₁
      (show G.nerve₁.obj (topGlobe 1).obj from r))) :=
  contractible_of_chart (puncturedIso (r := (show G.nerve₁.obj (topGlobe 1).obj from r))
    (Incidence.WordFibre.rigid r)) (Geometry.proposition_4_3_path r h)

namespace Planar
variable (r : C.Globe₂)

abbrev ProperCategory := Punctured C.nerve₂ (label r)
abbrev Left := flags (WeakUnits.Subdivision.ideals (precedence r))
abbrev Right := (Column.bases (free P).row r.principal.val).rest

def collapse (h : r.principal.val.count ≠ 0) :
    ProperCategory r ⥤ Joined (Left r) (Right r) :=
  readProper _ (label r) ⋙ functor (Computad.compare₂ r h) ⋙ toJoin _ _

/-- The forward map of Lemma 4.2 is induced by the collapse functor. -/
theorem lemma_4_2 (h : r.principal.val.count ≠ 0) :
    RealizesEquivalence (collapse r h) :=
  via_join (J := Left r) (L := Right r)
    (puncturedIso (r := label r) (Computad.PlanarFibre.rigid r))
    (Computad.compare₂ r h) (Computad.join₂ r h)

/-- Contractibility of the classifying space of the actual active category. -/
theorem proposition_4_3 (h : ¬ C.boxes.generated.has (x := (topGlobe 2).obj) r) :
    ContractibleSpace (classifying (ProperCategory r)) :=
  contractible_of_chart (puncturedIso (r := label r) (Computad.PlanarFibre.rigid r))
    (Geometry.proposition_4_3_planar r h)

end Planar

namespace Spatial
variable (r : C.Globe₃)

abbrev ProperCategory := Punctured C.nerve₃ (label r)
abbrev Left := flags (WeakUnits.Subdivision.ideals (precedence r))
abbrev Right := (Over.all (strict Z).high.stack r.principal.val).rest

def collapse (h : r.principal.val.count ≠ 0) :
    ProperCategory r ⥤ Joined (Left r) (Right r) :=
  readProper _ (label r) ⋙ functor (Computad.compare₃ r h) ⋙ toJoin _ _

/-- The forward map of Lemma 4.2 is induced by the collapse functor. -/
theorem lemma_4_2 (h : r.principal.val.count ≠ 0) :
    RealizesEquivalence (collapse r h) :=
  via_join (J := Left r) (L := Right r)
    (puncturedIso (r := label r) (Computad.SpatialFibre.rigid r))
    (Computad.compare₃ r h) (Computad.join₃ r h)

/-- Contractibility of the classifying space of the actual active category. -/
theorem proposition_4_3 (h : ¬ C.cubes.generated.has (x := (topGlobe 3).obj) r) :
    ContractibleSpace (classifying (ProperCategory r)) :=
  contractible_of_chart (puncturedIso (r := label r) (Computad.SpatialFibre.rigid r))
    (Geometry.proposition_4_3_spatial r h)

end Spatial

end
end WeakUnits.Geometry.Subdivision
