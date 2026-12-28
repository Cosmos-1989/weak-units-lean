module
public import Geometry.IntrinsicCellComponents

@[expose] public section

/-! # Path components in the simultaneous topological source and target fibre -/

namespace WeakUnits.Geometry.RecognitionTest
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive ComponentsOfSpace
open Cells Cells.Native Cells.Native.Recognition
open Tower.Coord (name read equivalent)
open Labels.Joint (individual)
open Outer (CompleteSegal)
open Rect.Multi (Top)
noncomputable section
variable {B : Type} {n d w : ℕ} {S : Signature B d w}

variable {A : Layer S} {h : d < w} {V : Tower w A.next n}
    {Y : B → Pre (theta (n+1))} (q : Recognition.Family (.step h A V) Y)

def onBoundary (b : A.Ends) (x : V.layer.X b) :=
  inFibre q b (name V x)

theorem onBoundary_eq (b : A.Ends) (x : V.layer.X b) :
    onBoundary q b x =
      Based.componentIso (fibreChart q b).toHomotopyEquiv (cell (U := V) (individual q) b x) :=
  rfl

theorem classifies_boundary (k : ∀ a, CompleteSegal (Y a))
    (t : ∀ a, Top (Y a)) (s : Covers (.step h A V) q) (b : A.Ends) :
    Classifies (equivalent V b) (onBoundary q b) := by
  have c := classifies_cells (U := V) (individual q) (hom_complete q k)
    (fun e => (t e.wall).homs (k _) _ _) s.2 b
  exact c.post (Based.componentIso (fibreChart q b).toHomotopyEquiv).toEquiv

def boundaryIso (k : ∀ a, CompleteSegal (Y a)) (t : ∀ a, Top (Y a))
    (s : Covers (.step h A V) q) (b : A.Ends) :
    Quot (equivalent V b) ≃ ZerothHomotopy (fibre q b) :=
  (classifies_boundary q k t s b).quotient

theorem boundaryIso_apply (k : ∀ a, CompleteSegal (Y a)) (t : ∀ a, Top (Y a))
    (s : Covers (.step h A V) q) (b : A.Ends) (x : V.layer.X b) :
    boundaryIso q k t s b (Quot.mk _ x) = onBoundary q b x := rfl

/-- The top cells themselves, with no quotient, parametrize all the
path components between a prescribed pair of penultimate labels. -/
theorem top_bijective {L : Layer A.next} {Z : B → Pre (theta 1)}
    (p : Recognition.Family (.step h A (.last L)) Z)
    (k : ∀ a, CompleteSegal (Z a)) (t : ∀ a, Top (Z a))
    (s : Covers (.step h A (.last L)) p) (b : A.Ends) :
    Function.Bijective (onBoundary p b) :=
  let c := classifies_boundary p k t s b
  ⟨fun x y => (c.detects x y).mpr,c.onto⟩

end
end WeakUnits.Geometry.RecognitionTest
