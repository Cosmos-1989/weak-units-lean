module
public import Geometry.IntrinsicPathSpaces

@[expose] public section

/-! # Returning to the two original maps into a common pure target -/
namespace WeakUnits.Geometry.Sites.Prescribed.Universal
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Diagrams (Pure)
noncomputable section
open Theta.Indexed Theta.Indexed.Computads
open Cells Cells.Native Cells.Native.Levels Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
open Theta.Positive.PureSite.Term (Cell Closed sections)
open Theta.Positive.PureSite.Extension
open Inert (domain includePart)
variable {n : ℕ} {U : SetPre (siteCat n)} {V : Pre (siteCat n)}
    {Y : SetPre (siteCat 4)} {R : Pre (siteCat 4)}
    {P : Four.{0}} {A : Fin 2 → Four.{0}} {Z : Pure} {X : Full (theta 4)}

variable (T : Part U) (F : Domains U V (nerve₄ P) (extend Z))

theorem of_pair (p : ∀ j, plain (A j) ⟶ Z) (a : ∀ j, StrictMap P (A j))
    (h : Computads.Families T F (Extension.endpoints (fun j => label (p j)) a)) :
    Extensions T F (pair a p) := by
  apply recover_target T F _ (recover Z)
  rw [← on_endpoints a p]
  have e : (fun j => p j ≫ eqToHom (recover Z).symm) =
      fun j => attached (A j) (extend Z) (label (p j)) :=
    funext fun j => ((attached (A j) (extend Z)).apply_symm_apply _).symm
  rw [e]
  exact of_labels T F (emptyEnd _) (fun j => (on₄ (a j)).seq (label (p j))) h

end
end WeakUnits.Geometry.Sites.Prescribed.Universal
