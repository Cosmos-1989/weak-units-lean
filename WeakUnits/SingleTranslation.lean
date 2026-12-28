module
public import WeakUnits.RightActionHomotopy

@[expose] public section

variable {width : Nat}

/-! # The strict DK test for each hom separately and one-sided detection on endomorphisms -/

namespace WeakUnits.Cells.Native.J
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf atoms down)
open Labels.Arrays
open Labels.Arrays.PointModel (indiscrete level vertex selectObj)
noncomputable section
variable {B C : Type} {d m n : Nat} {S : Signature B d width} {T : Signature C d width}
    {A : Layer S} {a : B}

open Labels.Arrays.PointModel
open Tower (Strict)
open Tower.Coord

variable {U : Tower width A.next n} {h : d < width} {x : A.X a} {e : d+1+n ≤ width}
    {q : U.layer.X (bd x x)}

open Tower.Tensor

open Tower.Tensor (Binary Functorial functorial_iff)

open Realization (send Pointwise)
open Pasting (Homotopic HEquiv)
open Pasting.Translation (hold hold_apply hold_path IsPoint evaluate)
open Pasting.Coordinates (joint)
variable (r : U.Recursive) (D : Binary h U a) (t : Choice e U q) (y : A.X a)

theorem Span.semantic [UpToFour width] {X : Tower width S n} {v : Span X a} (r : X.Recursive)
    (g : v.Regular) (p : v.projection.Marked) (m : v.action.Marked)
    (f : ∀ z : (theta n).Obj, Pasting.Map ((X.real a).obj z) ((X.real a).obj z))
    (c : ∀ z, Homotopic ((m.action ()).val z) (((p.action ()).val z).thenMap (f z))) :
    v.action.DK ↔ ∀ z, HEquiv (f z) := by
  have u := (cellular_iff _).mp g.1
  have b := (Strict.pointwise_cells u r p).mpr g.2.2.2.1 ()
  refine (Strict.criterion u r m).symm.trans ?_
  exact ⟨fun k z => HEquiv.cancel_left (b z) (HEquiv.transport (c z) (k () z)),
    fun k _ z => HEquiv.transport (c z).symm ((b z).comp (k z))⟩

include r
theorem left_dk_iff [UpToFour width] :
    ((leftPair (h := h) t y).seq (comp h U x x y)).DK ↔
      ∀ z, HEquiv (lambda D q y z) := by
  rw [left_factor]
  have c := (diagram_iff r).mp D.toDiagram
  have g := left_regular ((cellular_iff _).mpr r) ((closedAt_iff a r).mp c) t y
  exact Span.semantic r g (left_proj_marked r t y) (left_marked r c t y) _ (lambda_span r D t y)

theorem right_dk_iff [UpToFour width] :
    ((rightPair (h := h) t y).seq (comp h U y x x)).DK ↔
      ∀ z, HEquiv (rho D q y z) := by
  rw [right_factor]
  have c := (diagram_iff r).mp D.toDiagram
  have g := right_regular ((cellular_iff _).mpr r) ((closedAt_iff a r).mp c) t y
  exact Span.semantic r g (right_proj_marked r t y) (right_marked r c t y) _ (rho_span r D t y)

variable {p : U.layer.X (bd x x)} (k : WeakUnit D p)
include k

/-- A single strict composite at the endomorphism object suffices when a
unit at x is already known. The selector t is arbitrary. -/
theorem left_only [UpToFour width] :
    WeakUnit D q ↔ Tower.Tensor.Idempotent (U := U) h q ∧
      ((leftPair (h := h) t x).seq (comp h U x x x)).DK :=
  ⟨fun v => ⟨v.idem,(left_dk_iff r D t x).mpr (v.left x)⟩,
    fun ⟨i,z⟩ => (left_cancel r D k q).mpr
      ⟨i,injective_of_equiv ((left_dk_iff r D t x).mp z _)⟩⟩

theorem right_only [UpToFour width] :
    WeakUnit D q ↔ Tower.Tensor.Idempotent (U := U) h q ∧
      ((rightPair (h := h) t x).seq (comp h U x x x)).DK :=
  ⟨fun v => ⟨v.idem,(right_dk_iff r D t x).mpr (v.right x)⟩,
    fun ⟨i,z⟩ => (right_cancel r D k q).mpr
      ⟨i,injective_of_equiv ((right_dk_iff r D t x).mp z _)⟩⟩

end
end WeakUnits.Cells.Native.J
