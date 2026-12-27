module
public import WeakUnits.RecognizedFunctors

@[expose] public section

/-! # Dwyer–Kan equivalence detected on either side of a comparison square -/
namespace WeakUnits.Cells.Native.Recognition
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf atoms down entry ClassOf Correct point cell inner room)
open Outer (CompleteSegal ob)
open Disks (globes pair)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {a : B}

open Labels.Joint (individual Dense)
open Rect.Multi (Top)
variable {U : Tower w S n} {Y : B → Pre (theta n)}

namespace Rectangular
open Rect (rho)
open PositiveFamily (LabelsAt Test)

variable {C : Type} {S' : Signature C d w} {V : Tower w S' n} {Z : C → Pre (theta n)}
    {f : FaceMap S S'} {q : Family U Y} {p : Family V Z}
    {u : Label U Y} {v : Label V Z}
    {m : Tower.Strict f U V} {g : ∀ a, Transform (Y a) (Z (f.map a))}

variable {j : ∀ a, Transform (U.real a) (Y a)}
    {b : ∀ a, Transform (V.real a) (Z a)}
    (r : Induces u j) (s : Induces v b) (l : ∀ a, CompleteSegal (Z a))

variable (k : ∀ a, CompleteSegal (Y a))
    (t : ∀ a, Top (Y a)) (w' : ∀ a, Top (Z a)) (p₀ : Covered u) (p₁ : Covered v)

open Pasting (HEquiv)

theorem RealSquare.detects {c : m.Marked} (e : RealSquare c j b g)
    (d : ∀ a, Realization.Pointwise (j a)) (a) (w : Realization.Pointwise (b (f.map a))) :
    Realization.Pointwise (Tower.Strict.Marked.action c a) ↔ Realization.Pointwise (g a) := by
  constructor
  · intro f x
    exact HEquiv.cancel_left (d a x) (HEquiv.transport
      (Realization.at_shape (e a).symm x) ((f x).comp (w x)))
  intro f x
  exact HEquiv.cancel_right (w x) (HEquiv.transport
    (Realization.at_shape (e a) x) ((d a x).comp (f x)))

variable (e : Square m g u v)
include k l t w' p₀ p₁ e

theorem Square.dk_iff : m.DK ↔ ∀ a, Realization.Pointwise (g a) := by
  obtain ⟨d,j,h,r⟩ := recognition k t p₀
  obtain ⟨a,b,m',s⟩ := recognition l w' p₁
  have c := Square.marked l e k t w' p₀ p₁
  have i := (natural_iff r s l c).mp e
  exact (Tower.Strict.criterion d a c).symm.trans (forall_congr' fun x =>
    RealSquare.detects i h x (m' _))

end Rectangular
end
end WeakUnits.Cells.Native.Recognition
