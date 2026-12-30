module
public import Geometry.PureReplacementObject
public import Geometry.PlainRelativeComparison

@[expose] public section

/-! # The two labellings and the comparison test on the original unaugmented target -/
namespace WeakUnits.Geometry.Sites.Prescribed
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Diagrams (PositiveFibrant ObjectPresentation Pure restrictFull)
noncomputable section
open Theta.Indexed
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Theta.Positive.PureSite.Term (Closed sections)
open Theta.Positive.PureSite.Extension
open Inert (domain includePart)
variable {n : ℕ} {N : System initial.{0} (site n)} {I : Type}
    {V : Pre (siteCat n)} {Y : SetPre (siteCat 4)} {R : Pre (siteCat 4)}
    {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    {P : Four.{0}} {A : Fin 2 → Four.{0}} {Z : Pure} {X : Full (theta 4)}
theorem recover (Z : Pure) : target (extend Z) = Z := rebuild_positive Z

def label (a : plain P ⟶ Z) : AtThree.FullLabels P (extend Z) :=
  (attached P (extend Z)).symm (a ≫ eqToHom (recover Z).symm)

def Compares (r : Replacement X Z) (k : Complete X) (p : plain P ⟶ Z) :=
  PureRows.Comparison (r.presents k) (label p)

theorem components (r : Replacement X Z) (k : Complete X) (t : Truncated X)
    (p : plain P ⟶ Z) :
    Compares r k p ↔ ComponentComparison (label p) :=
  PureRows.section_nine ((complete_iff _).mp k) ((truncated_iff _).mp t) (r.presents k)

def pair (a : ∀ j, StrictMap P (A j)) (p : ∀ j, plain (A j) ⟶ Z) (j : Fin 2) :
    plain P ⟶ Z := action (on₄ (a j)) ≫ p j

theorem on_endpoints (a : ∀ j, StrictMap P (A j)) (p : ∀ j, plain (A j) ⟶ Z) :
    endpoints a (R := extend Z) (fun j => p j ≫ eqToHom (recover Z).symm) =
      fun j => pair a p j ≫ eqToHom (recover Z).symm := by
  funext j
  exact (Category.assoc _ _ _).symm

end
end WeakUnits.Geometry.Sites.Prescribed
