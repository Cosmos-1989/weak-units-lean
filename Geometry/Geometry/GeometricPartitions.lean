module
public import Geometry.ActivePresentations
public import Geometry.PartitionGrothendieck

@[expose] public section

/-! # The free computad subdivision categories as Grothendieck constructions -/

namespace WeakUnits.Geometry.Subdivision
open CategoryTheory Opposite
open scoped Simplicial
open WeakUnits.CutMaps (Thin)
noncomputable section
variable {I J L : Thin} {m n k : ℕ}

open Theta Collapse Rewriting WeakUnits.Interval Stack Strict3 Cube
open Labelled
variable {P : Rules} {Z : Three P} {C : Computad Z}

namespace Planar
open Computad.PlanarFibre
variable (r : C.Globe₂)

abbrev label : C.nerve₂.obj (topGlobe 2).obj := r

abbrev fibres := planeAssembly r.principal.val
abbrev precedence := (planeBook P).R r.principal.val
abbrev listing := (planeBook P).listed r.principal.val
abbrev Slots := (fibres r).slots
abbrev Target := Assembly (Slots r) (precedence r) (listing r)

/-- Lemma 4.1 with the active maps as morphisms, before taking nerves. -/
def presentation : IsoCat (Labelled C.nerve₂ (label r)) (Target r) :=
  ((strictIso (r := label r) (rigid r)).trans (iso (partitions r))).trans
    (pairsIso (Slots r) (precedence r) (listing r))

theorem presentation_obj (p : Labelled C.nerve₂ (label r)) :
    (presentation r).functor.obj p = assembleObj (Slots r) (precedence r) (listing r)
      ((fibres r).partitioned (attached₂ P)
        ⟨(erase p.data).base,(erase p.data).columns⟩) :=
  congrArg (assembleObj (Slots r) (precedence r) (listing r)) (partitions_at p.data)

theorem presentation_base (p : Labelled C.nerve₂ (label r)) :
    ((presentation r).functor.obj p).base = (erase p.data).base :=
  congrArg (fun q : Target r => q.base) (presentation_obj r p)

def homeo : classifying (Labelled C.nerve₂ (label r)) ≃ₜ classifying (Target r) :=
  classifyingIso (presentation r)

end Planar

namespace Spatial
open Computad.SpatialFibre
variable (r : C.Globe₃)

abbrev label : C.nerve₃.obj (topGlobe 3).obj := r

abbrev fibres := spaceAssembly r.principal.val
abbrev precedence := (spaceBook Z).R r.principal.val
abbrev listing := (spaceBook Z).listed r.principal.val
abbrev Slots := (fibres r).slots
abbrev Target := Assembly (Slots r) (precedence r) (listing r)

/-- Lemma 4.1 with the active maps as morphisms, before taking nerves. -/
def presentation : IsoCat (Labelled C.nerve₃ (label r)) (Target r) :=
  ((strictIso (r := label r) (rigid r)).trans (iso (partitions r))).trans
    (pairsIso (Slots r) (precedence r) (listing r))

theorem presentation_obj (p : Labelled C.nerve₃ (label r)) :
    (presentation r).functor.obj p = assembleObj (Slots r) (precedence r) (listing r)
      ((fibres r).partitioned (attached₃ Z)
        ⟨(erase p.data).base,(erase p.data).columns⟩) :=
  congrArg (assembleObj (Slots r) (precedence r) (listing r)) (partitions_at p.data)

theorem presentation_base (p : Labelled C.nerve₃ (label r)) :
    ((presentation r).functor.obj p).base = (erase p.data).base :=
  congrArg (fun q : Target r => q.base) (presentation_obj r p)

def homeo : classifying (Labelled C.nerve₃ (label r)) ≃ₜ classifying (Target r) :=
  classifyingIso (presentation r)

end Spatial

end
end WeakUnits.Geometry.Subdivision
