module
public import Geometry.ReadRelativeHomotopy

@[expose] public section

/-! # The prescribed extension space in ordinary simplicial presheaves -/
namespace WeakUnits.Geometry.Sites.Prescribed
open CategoryTheory Opposite
open scoped Simplicial
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue Fills)
open Diagrams.Families renaming tensorMap → paramMap
open Theta Theta.Site Theta.Positive
open Inert (domain includePart)
noncomputable section
variable {C : Theta.Cat} {W : Wide C} {U : SetPre (Augmented.cat W)}
  {D : Part U} {Y : Pre (Augmented.cat W)}
  {b : Fin 2 → (nerve U ⟶ target Y)}
  {a : tensorValue (domain D) Δ[1] ⟶ target Y}

namespace Reading
variable (w : Reading D b a)

def solutionIso : diagram (Indexed.Extensions (select Y (top D)) w.ends w.path) ≅
    solutions (embedding D) b a := by
  let r := prismIso (fun t _ => w.empty t) (fun t _ => w.empty t) (top D) w.ends w.path
  refine r ≪≫ changeSolutions (total U) (include_embedding (top D)) w.left _ ≪≫ ?_
  exact eqToIso (congrArg (solutions (embedding D) b) w.right)

def solutionHomeo :
    Geometry.space (Indexed.Extensions (select Y (top D)) w.ends w.path) ≃ₜ
      toTop.obj (solutions (embedding D) b a) :=
  TopCat.homeoOfIso (toTop.mapIso w.solutionIso)

theorem joins :
    Joins (embedding D) a (b 0) (b 1) ↔
      Pasting.Arc.Joins (select Y (top D)) w.path (w.ends 0) (w.ends 1) := by
  refine Iff.trans ?_ (joins_iff (fun t _ => w.empty t) (fun t _ => w.empty t)
    (top D) w.path (w.ends 0) (w.ends 1)).symm
  have j := include_embedding (top D)
  constructor
  · intro h
    have g := transport_joins (total U).symm (return_leg (total U) j)
      (return_end (total U) w.left) h
    rw [w.right]
    exact g
  intro h
  have g := transport_joins (total U) j w.left h
  rw [w.right] at g
  exact g

end Reading

end
end WeakUnits.Geometry.Sites.Prescribed
