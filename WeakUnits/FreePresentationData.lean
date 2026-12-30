module
public import WeakUnits.TransportPresentations
public import WeakUnits.TowerGeneratorImages

@[expose] public section

/-! # The punctured nerve of a term in the given free tower -/
namespace WeakUnits.Theta.Indexed.Computads
open Site Positive Positive.PureSite
open Positive.PureSite.Term (Cell Direct Closed sections)
open Positive.PureSite.Extension
open Cells Cells.Plane Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open CellLevel Bundle
noncomputable section
variable {n : Nat} {L : CellLevel n} {P Q A B : Four.{0}}
    {I O : Type} {U V : SetPre (siteCat n)}

open Positive.PureSite.Term (AtomicFamily)
namespace Adjoin
open Assignment Canonical
variable (X : Adjoin at₁ (onObjectsOnly O)) (Y : Adjoin at₂ X.out) (Z : Adjoin at₃ Y.out)
open Positive.PureSite.Term (HasRoutes PresentationData presentations)

def on_alphabet {N : System initial.{0} (site n)} (M : Alphabet N I)
    (c : n = 1 → ∀ p, ¬ M.generated p → Nonempty (Bar.Contracts (presentations p))) :
    PresentationData M.generated where
  grade := ⟨Diagram.weight N PUnit.unit M.arity,
    fun x => M.arity.pos (a := PUnit.unit) x,M.generated_iff,Diagram.ranked M.measured⟩
  connected := M.components
  paths := c

def edges_data : PresentationData X.generator :=
  (on_alphabet (letters₁ X.E) (fun _ => contracts₁ X.E)).transport
    (X.pathIso.nerve at₁.hi) X.match_edges

def faces_data : PresentationData Y.generator :=
  (on_alphabet (letters₂ (G X Y)) (by omega)).transport
    ((planeIso X Y).nerve at₂.hi) (match_faces X Y)

def solids_data : PresentationData Z.generator :=
  (on_alphabet (letters₃ (H X Y Z)) (by omega)).transport
    ((volumeIso X Y Z).nerve at₃.hi) (match_solids X Y Z)

theorem lemma_9_1 :
    (∀ p, ¬ X.generator p → HasRoutes p ∧ Nonempty (Bar.Contracts (presentations p))) ∧
    (∀ p, ¬ Y.generator p → HasRoutes p) ∧
    (∀ p, ¬ Z.generator p → HasRoutes p) :=
  ⟨fun p h => ⟨X.edges_data.connected p h,X.edges_data.paths rfl p h⟩,
    (faces_data X Y).connected,(solids_data X Y Z).connected⟩

end Adjoin

end
end WeakUnits.Theta.Indexed.Computads
