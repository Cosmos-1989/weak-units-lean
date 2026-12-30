module
public import WeakUnits.ExactRootRelabelling
public import WeakUnits.FreePresentationData

@[expose] public section

/-! # Detection of generators by the actual punctured nerves -/
namespace WeakUnits.Theta.Indexed.Computads.Adjoin
open Site Positive Positive.PureSite
open Cells Cells.Plane Cells.Native Cells.Native.Levels Cells.Native.FreeSource
open CellLevel Bundle Assignment Canonical
open Cells.Native.RootGraph
open Positive.PureSite.Term (Cell Presentation HasRoutes)
noncomputable section
variable {O : Type} (X : Adjoin at₁ (onObjectsOnly O)) (Y : Adjoin at₂ X.out) (Z : Adjoin at₃ Y.out)

theorem edge_presentations : Exact X.generator :=
  (exact_1 X.E).transport (X.pathIso.nerve at₁.hi) X.match_edges

theorem face_presentations : Exact Y.generator :=
  (exact_2 (G X Y)).transport ((planeIso X Y).nerve at₂.hi) (match_faces X Y)

theorem solid_presentations : Exact Z.generator :=
  (exact_3 (H X Y Z)).transport ((volumeIso X Y Z).nerve at₃.hi) (match_solids X Y Z)

theorem exact_presentations :
    Exact X.generator ∧ Exact Y.generator ∧ Exact Z.generator :=
  ⟨X.edge_presentations,face_presentations X Y,solid_presentations X Y Z⟩

end
end WeakUnits.Theta.Indexed.Computads.Adjoin
