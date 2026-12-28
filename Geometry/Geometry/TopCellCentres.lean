module
public import Geometry.BoundaryCellComponents
public import Geometry.NamedReduction

@[expose] public section

/-! # Top-cell names as stationary centres in the prescribed boundary fibre -/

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

variable {L : Layer S} {Y : B → Pre (theta 0)}
    (q : Recognition.Family (.last L) Y)

/-- The simplex of a top cell at the unique zero-dimensional shape. -/
def topVertex (a : B) (u : L.X a) : ((Y a).obj (theta 0).pt).obj 0 :=
  PositiveFamily.label q a u

theorem top_components (k : ∀ a, CompleteSegal (Y a))
    (t : ∀ a, Top (Y a)) (s : Covers (.last L) q) (a : B) :
    Function.Bijective (fun u => ((Y a).obj (theta 0).pt).cls (topVertex q a u)) := by
  have c := classifies_cells q k t s a
  have j : Function.Bijective (cell q a) := ⟨fun x y => (c.detects x y).mpr,c.onto⟩
  have e : (fun u => ((Y a).obj (theta 0).pt).cls (topVertex q a u)) =
      homeomorphism _ ∘ (cell q a) :=
    funext fun u => (send_class q a u).symm
  rw [e]
  exact (homeomorphism _).bijective.comp j

theorem discrete_reduction (k : ∀ a, CompleteSegal (Y a))
    (t : ∀ a, Top (Y a)) (s : Covers (.last L) q) (a : B) :
    Fibrewise.ReducesTo (fun u => vertex _ (topVertex q a u)) :=
  Fibrewise.of_vertices (t a) (topVertex q a) (top_components q k t s a) (.refl _)

variable {A : Layer S} {h : d < w} {M : Layer A.next} {Z : B → Pre (theta 1)}
    (p : Recognition.Family (.step h A (.last M)) Z)

def topPoint (b : A.Ends) (x : M.X b) : fibre p b :=
  fibreChart p b (vertex _ (topVertex (L := M) (individual p) b x))

theorem topPoint_eq (b : A.Ends) (x : M.X b) :
    ZerothHomotopy.mk (topPoint p b x) = onBoundary p b x := rfl

theorem fixed_top (k : ∀ a, CompleteSegal (Z a)) (t : ∀ a, Top (Z a))
    (s : Covers (.step h A (.last M)) p) (b : A.Ends) :
    Fibrewise.ReducesTo (topPoint p b) :=
  Fibrewise.of_vertices ((t b.wall).homs (k _) _ _) (topVertex (L := M) (individual p) b)
    (top_components _ (hom_complete p k) (fun e => (t e.wall).homs (k _) _ _) s.2 b)
    (fibreChart p b)

end
end WeakUnits.Geometry.RecognitionTest
