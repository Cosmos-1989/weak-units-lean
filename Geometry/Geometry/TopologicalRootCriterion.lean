module
public import Geometry.RouteRecognition
public import Geometry.TowerPresentationSpaces
public import WeakUnits.ActualRootCriteria

@[expose] public section

/-! # Emptiness, connectedness and recognition of free generators -/
namespace WeakUnits.Geometry.FreeTowers
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Positive.PureSite.Term (Cell PresentationData presentations)
open Theta.Indexed Theta.Indexed.Computads Theta.Indexed.CellLevel
open Cells Cells.Native Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Native.Levels Cells.Native.RootGraph
open Adjoin
variable {n : ℕ} {U : SetPre (siteCat n)} {O : Type}

/-- On these nerves having a point is equivalent to path connectedness.
The empty case distinguishes generators. -/
def Detects (G : Cell U → Prop) :=
  ∀ x, (G x ↔ IsEmpty (displayed x)) ∧
    (¬ G x ↔ Nonempty (displayed x)) ∧
    (¬ G x ↔ PathConnectedSpace (displayed x))

theorem geometric {G : Cell U → Prop} (w : RootGraph.Exact G) : Detects G := by
  intro x
  obtain ⟨a,b⟩ := w x
  have l : ¬ G x ↔ Nonempty (displayed x) := a.trans (nerve_has_point (J := presentations x)).symm
  refine ⟨?_,l,b.trans (connected_nerve_iff (J := presentations x)).symm⟩
  rw [← not_nonempty_iff,l.symm,not_not]

theorem detects_generators (E : Adjoin at₁ (onObjectsOnly O)) (F : Adjoin at₂ E.out)
    (G : Adjoin at₃ F.out) :
    Detects E.generator ∧ Detects F.generator ∧ Detects G.generator := by
  obtain ⟨e,f,g⟩ := exact_presentations E F G
  exact ⟨geometric e,geometric f,geometric g⟩

theorem edges_contract (E : Adjoin at₁ (onObjectsOnly O))
    (x : Cell _) : ¬ E.generator x ↔ ContractibleSpace (displayed x) := by
  refine ⟨fun h => contracted_nerve (E.edges_data.paths rfl x h).some,fun h => ?_⟩
  exact ((geometric E.edge_presentations x).2.1).mpr inferInstance

theorem fourth_stage {U : Layer (objects O).next} {V : Layer U.next}
    {W : Layer V.next} (G : W.Ends → Type) :
    Detects (letters₄ G).generated := geometric (exact_4 G)

end
end WeakUnits.Geometry.FreeTowers
