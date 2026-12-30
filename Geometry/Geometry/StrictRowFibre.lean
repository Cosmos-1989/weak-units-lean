module
public import Geometry.StrictRowEndpoints

@[expose] public section

/-! # The previous-dimensional hom object is the actual pullback over the two vertices -/
namespace WeakUnits.Geometry.GlobularRows.Ends
open CategoryTheory Limits Theta Theta.Positive Cells.Native
open StrictProducts (Source obj)
open GlobularRows.Spine (level)
open Cells.Native.Globular (Arrow)
open ModelFor.Horizontal (root alongFace)
open ModelFor.Endpoints (hom name inc)
open Unital.Blocks (pick)
noncomputable section
variable {n : ℕ} {A : Cells.Layer (Cells.initial (n+1))} {W : Tower (n+1) A.next n}
    {h : 0 < n+1} (r : (Tower.step h A W).Recursive) (x y : A.X PUnit.unit)
    {T : Source n}
abbrev erase (T : Source n) : T ⟶ Terminal.one n := J.terminalArrow T.val

theorem square :
    inclusion r x y ≫ ends r = erase (fibre r x y) ≫ fixed r x y := by
  have e : (𝟙 (fibre r x y) ≫ inclusion r x y) ≫ ends r =
      erase (fibre r x y) ≫ fixed r x y :=
    (square_iff r x y _ _).mpr
      ⟨ModelFor.Endpoints.source r (x := x) (y := y) (Globular.Arrow.id _),
       ModelFor.Endpoints.target r (x := x) (y := y) (Globular.Arrow.id _)⟩
  exact (congrArg (fun p => p ≫ ends r) (Category.id_comp (inclusion r x y))).symm.trans e

variable (S : PullbackCone (ends r) (fixed r x y))
def induced : S.pt ⟶ fibre r x y :=
  ModelFor.Endpoints.restrict r S.fst ((square_iff r x y _ _).mp S.condition).1
    ((square_iff r x y _ _).mp S.condition).2

theorem recover : induced r x y S ≫ inclusion r x y = S.fst :=
  ModelFor.Endpoints.factor r S.fst ((square_iff r x y _ _).mp S.condition).1
    ((square_iff r x y _ _).mp S.condition).2

theorem pullback : IsPullback (inclusion r x y) (erase (fibre r x y)) (ends r) (fixed r x y) :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk (square r x y) (induced r x y)
    (recover r x y) (fun _ => (Terminal.isTerminal n).hom_ext _ _)
    (fun s _ e _ => ModelFor.Endpoints.cancel r (x := x) (y := y)
      (e.trans (recover r x y s).symm)))

end
end WeakUnits.Geometry.GlobularRows.Ends
