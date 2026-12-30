module
public import Geometry.LambdaOnDiagrams
public import Geometry.EnrichedSectionLocalization

@[expose] public section

/-! # A single strict DK refinement from independently labelled diagrams -/
namespace WeakUnits.Geometry.Sites.MarkedCompletion
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site Theta.Positive
open Cylinders
open Disks (globes)
noncomputable section
namespace FullCylinder
open Ordinary (Relative RelFun Zigzag)
open ObjectProperty (homMk)
open GlobularCylinder (forward)
open Cells.Native
open Enrichment.Reconstruction (reverse single_refinement)
open PrescribedFillers.Tower.Enriched (realization inverse_diagrams)
open Diagrams.Free.Enriched (reconstruct)
open Ordinary (DiagramSpan)
variable {I : Ordinary.Relative.{0,0}} {A C : RelFun I (Enrichment.relative 3)}
    {B D : RelFun I (thetaModels 4)}

abbrev EnrichedLabels (A : RelFun I (Enrichment.relative 3)) (B : RelFun I (thetaModels 4)) :=
  Labelling (A.follow (reverse 3)) B

variable (p : EnrichedLabels A B) (q : EnrichedLabels C D)

theorem enriched_weak (w : p.Universal) {i j : I.Obj} (f : I.Hom i j) :
    (Enrichment.relative 3).weak (A.map f) ↔ (thetaModels 4).weak (B.map f) :=
  (Enrichment.Reconstruction.detects (A.map f)).symm.trans (weak_iff p w f)

private theorem associate {R S T : Ordinary.Relative.{1,0}}
    (U : RelFun I R) (F : RelFun R S) (G : RelFun S T) {V : RelFun I T}
    (z : Ordinary.Zigzag ((U.follow F).follow G) V) :
    Ordinary.Zigzag (U.follow (F.follow G)) V := z

theorem enriched_zigzag (w : p.Universal) :
    Ordinary.Zigzag (A.follow PrescribedFillers.Tower.Enriched.realization) B :=
  associate A (reverse 3) (GlobularCylinder.forward 4) (relative_zigzag p w)

theorem refinement (w : p.Universal) :
    DiagramSpan A (B.follow reconstruct) :=
  ((single_refinement.represent inverse_diagrams B).2 A).mp (.rev (enriched_zigzag p w))

theorem compare_diagrams (w : p.Universal) (v : q.Universal) :
    DiagramSpan A C ↔ Ordinary.Zigzag B D := by
  have l := enriched_zigzag p w
  have r := enriched_zigzag q v
  rw [single_refinement.through inverse_diagrams]
  exact ⟨fun s => .join (.rev l) (.join s r),fun t => .join l (.join t (.rev r))⟩

theorem common_refinement (q : EnrichedLabels C B) (w : p.Universal) (v : q.Universal) :
    DiagramSpan A C :=
  (compare_diagrams p q w v).mpr (.refl B)

end FullCylinder
end
end WeakUnits.Geometry.Sites.MarkedCompletion
