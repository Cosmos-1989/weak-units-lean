module
public import WeakUnits.UniformAttachments

@[expose] public section

/-! # The labelled tower associated with specified fillers of the three families -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad NerveStep
variable {X Y Z : Pre (theta 4)}
    {A : Paths X} {A' : Paths Y} {A'' : Paths Z}
    {B : Plane A} {B' : Plane A'} {B'' : Plane A''}
noncomputable section

namespace Tower

open Cellular Erasure

structure Choices (X : Pre (theta 4)) where
  path : Fillers shapes₁ (X.level 0)
  plane : Fillers shapes₂ (X.level 0)
  space : Fillers shapes₃ (X.level 0)

namespace Choices
variable (F : Choices X) (G : Choices Y) (H : Choices Z)

structure Preserved (g : Transform X Y) : Prop where
  path : Cellular.Preserves F.path G.path (g.level 0)
  plane : Cellular.Preserves F.plane G.plane (g.level 0)
  space : Cellular.Preserves F.space G.space (g.level 0)

def paths : Paths X :=
  ⟨chosen (fits_edges X) (layers₁ X) F.path,chosen_extends _ _ _⟩

def planeStage : Plane F.paths :=
  ⟨chosen F.paths.fits (layers₂ F.paths) F.plane,chosen_extends _ _ _⟩

def spaceStage : Space F.planeStage :=
  ⟨chosen F.planeStage.fits (layers₃ F.planeStage) F.space,chosen_extends _ _ _⟩

def tower : Tower X := ⟨F.paths,F.planeStage,F.spaceStage⟩

variable {F G H} {g : Transform X Y} {k : Transform Y Z}

theorem objects_map (g : Transform X Y) :
    (objects X).seq (g.level 0) = (discreteMap _ (onEdges g).obj).seq (objects Y) := by
  apply NatMap.ext
  intro x t
  exact (g.level 0).natural ((theta 4).last x) (show V X disk₀ from t)

namespace Preserved
variable (p : F.Preserved G g)

theorem words (p : F.Preserved G g) : Commutes₁ F.paths G.paths g :=
  chosen_map (fits_edges X) (fits_edges Y) (respects₁ (onEdges g)) p.path
    _ _ (onEdges g).first.lower (onEdges g).first.top (objects_map g) (fun _ => rfl)

theorem panels : Commutes₂ F.planeStage G.planeStage p.words :=
  chosen_map F.paths.fits G.paths.fits (respects₂ (onBoxes p.words)) p.plane
    _ _ (onBoxes p.words).second.lower (onBoxes p.words).second.top p.words (fun _ => rfl)

def map (p : F.Preserved G g) : Third F.tower.boxes G.tower.boxes := onCubes p.panels

theorem volumes :
    F.tower.cubes.label.seq (g.level 0) = p.map.three.seq G.tower.cubes.label :=
  chosen_map F.planeStage.fits G.planeStage.fits (respects₃ p.map) p.space
    _ _ p.map.third.lower p.map.third.top p.panels (fun _ => rfl)

end Preserved
end Choices
end Tower
end
end WeakUnits.Rewriting.Construction
