module
public import Geometry.TopCellCentres

@[expose] public section

/-! # Exact recognition by intrinsic cell classes on every prescribed boundary -/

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

variable {U : Tower w S n} {Y : B → Pre (theta n)} (q : Recognition.Family U Y)

def boundaryPoint {A : Layer S} {h : d < w} {V : Tower w A.next n}
    {Z : B → Pre (theta (n+1))} (p : Recognition.Family (.step h A V) Z)
    (b : A.Ends) (x : V.layer.X b) : fibre p b :=
  fibreChart p b (vertex _ (PositiveFamily.label (individual p) b (name V x)))

theorem boundaryPoint_eq {A : Layer S} {h : d < w} {V : Tower w A.next n}
    {Z : B → Pre (theta (n+1))} (p : Recognition.Family (.step h A V) Z)
    (b : A.Ends) (x : V.layer.X b) :
    ZerothHomotopy.mk (boundaryPoint p b x) = onBoundary p b x := rfl

/-- All named hom fibres use the original two endpoints. At the last
step the entire family of named vertices is stationary during reduction. -/
def ExactCells {B : Type} {d n : ℕ} {S : Signature B d w}
    (U : Tower w S n) {Y : B → Pre (theta n)} (q : Recognition.Family U Y) : Prop :=
  match B, d, n, S, U, Y, q with
  | _, _, _, _, .last L, _, p =>
    (∀ a, Classifies (equivalent (.last L) a) (cell p a)) ∧
      ∀ a, Fibrewise.ReducesTo (fun u => vertex _ (topVertex p a u))
  | _, _, m+1, _, .step j A V, _, p =>
    (∀ a, Classifies (equivalent (.step j A V) a) (cell p a)) ∧
      (∀ b, Classifies (equivalent V b) (onBoundary p b)) ∧
      (m = 0 → ∀ b, Fibrewise.ReducesTo (boundaryPoint p b)) ∧
      ExactCells V (individual p)

theorem exact_cells (k : ∀ a, CompleteSegal (Y a)) (t : ∀ a, Top (Y a))
    (s : Covers U q) : ExactCells U q := by
  induction U with
  | last L => exact ⟨classifies_cells q k t s,discrete_reduction q k t s⟩
  | step h A V ih =>
    refine ⟨classifies_cells q k t s,classifies_boundary q k t s,?_,
      ih (individual q) (hom_complete q k) (fun e => (t e.wall).homs (k _) _ _) s.2⟩
    intro e
    subst e
    cases V with
    | last L => exact fixed_top q k t s

theorem covered (c : ExactCells U q) : Covers U q := by
  induction U with
  | last L =>
    apply (PositiveFamily.exact_iff q).mp
    exact (classifies q).mp fun a => ⟨fun x y => ((c.1 a).detects x y).mpr,(c.1 a).onto⟩
  | step h A V ih =>
    refine ⟨?_,ih (individual q) c.2.2.2⟩
    intro a v
    obtain ⟨x,e⟩ := (c.1 a).onto (.mk (vertex _ v))
    exact ⟨x,(send_class q a (name (.step h A V) x)).symm.trans
      ((congrArg (homeomorphism _) e).trans (at_vertex v))⟩

theorem exact_iff (k : ∀ a, CompleteSegal (Y a)) (t : ∀ a, Top (Y a)) :
    ExactCells U q ↔ covers U q :=
  (show ExactCells U q ↔ Covers U q from ⟨covered q,exact_cells q k t⟩).trans
    ((PositiveFamily.restriction q).symm.trans (criteria U q).symm)

end
end WeakUnits.Geometry.RecognitionTest
