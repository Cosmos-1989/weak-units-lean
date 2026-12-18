module
public import WeakUnits.FreeErasure
public import WeakUnits.ComputadSegal

@[expose] public section

/-! # Active lifting data for typed words, planar pastings and spatial pastings -/
namespace WeakUnits.Rewriting.Computad
open Theta Site Collapse Interval NerveStep
variable {P P' P'' : Rules} {Z : Three P} {Z' : Three P'} {Z'' : Three P''}
    {C : Computad Z} {D : Computad Z'} {E : Computad Z''}
noncomputable section

def pathGeometry (C : Computad Z) : C.pathStep.Geometry where
  strict := ordinary_strict C.graph.paths
  detect := C.graph.grade₁.detects
  weights := C.graph.unaryWeights
  suitable :=
    { rigid := fun q => Incidence.WordFibre.rigid q.val
      preserves := fun _ q => C.graph.preserve₁ q.nd
      conical := fun r => (C.graph.path_proper r.val r.property).1
      finite := fun r => (C.graph.path_proper r.val r.property).2 }
  high := C.graph.located₁
  low := low_of_pull (L := discrete (theta 0) C.graph.Obj) C.pathStep
  nondegenerate := C.graph.grade₁.reduced C.graph.located₁

def planeGeometry (C : Computad Z) : C.planeStep.Geometry where
  strict := C.strict₂
  detect := C.grade₂.detects
  weights := C.binaryWeights
  suitable :=
    { rigid := fun q => PlanarFibre.rigid q.val
      preserves := fun _ q => C.preserve₂ q.nd
      conical := fun r => (C.plane_proper r.val r.property).1
      finite := fun r => (C.plane_proper r.val r.property).2 }
  high := C.located₂
  low := low_of_pull C.planeStep
  nondegenerate := C.grade₂.reduced C.located₂

def spaceGeometry (C : Computad Z) : C.spaceStep.Geometry where
  strict := C.strict₃
  detect := C.grade₃.detects
  weights := C.ternaryWeights
  suitable :=
    { rigid := fun q => SpatialFibre.rigid q.val
      preserves := fun _ q => C.preserve₃ q.nd
      conical := fun r => (C.spatial_proper r.val r.property).1
      finite := fun r => (C.spatial_proper r.val r.property).2 }
  high := C.located₃
  low := low_of_pull C.spaceStep
  nondegenerate := C.grade₃.reduced C.located₃
end
end WeakUnits.Rewriting.Computad
