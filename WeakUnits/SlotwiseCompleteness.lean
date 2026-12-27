module
public import WeakUnits.SlotwiseRows

@[expose] public section

/-! # Propagating completeness from individual suspended columns to a whole row -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section


namespace Thicken
open Collapse.Wreath

variable {C D : Cat} {F G H : Theta.Fun C D}

open Boundary (graph)
open Pasting (StringDiagram)
variable (a : Direction F G) (T : Pre (wreath D)) (S : Shape C)

variable {W : Wide D} {Z : Simp} (A : Boundary (restrict W.step T) Z)

open Pasting.Degeneracy (inject)
open Pasting.ComponentsOf (inject_iff image_iff)
variable {U : Support D} (k : A.Good U.wreathSystem) (z : KanObject Z)

include k

theorem read_equiv (R : Shape D) : HEquiv (read T A R) :=
  (HEquiv.of_trivial (k.spinal R)).comp (HEquiv.of_iso (A.strings _))

variable (e : ∀ i, HEquiv (inject (T.act (up (a.val (S.slot i))))))
include z e

theorem row_equiv : HEquiv (inject (T.act (a.lifted S))) := by
  have p : KanObject (T.obj (pt D)) := Pasting.KanFibration.domain (k.kan (pt D)) z
  apply (inject_iff (f := T.act (a.lifted S)) (g := (rows a T S).map)
    (fun t => (read_eq a T S A t).symm) (read_equiv T A k _) (read_equiv T A k _)).mpr
  exact (rows a T S).saturated_map p p (fun _ => k.tests.source _)
    (fun _ => k.tests.source _) ⟨Pasting.identity _,.refl _,.refl _⟩ e

theorem row_image {m} (x : (T.obj (F.onShape S)).obj m) :
    (T.act (a.lifted S)).saturation.has x ↔
      ∀ i, (T.act (up (a.val (S.slot i)))).saturation.has
        ((T.act (column (F.onShape S) i)).app x) := by
  have p : KanObject (T.obj (pt D)) := Pasting.KanFibration.domain (k.kan (pt D)) z
  have l := image_iff (f := T.act (a.lifted S)) (g := (rows a T S).map)
    (fun t => (read_eq a T S A t).symm) (read_equiv T A k _) (read_equiv T A k _) x
  exact l.symm.trans ((rows a T S).columns_iff p p (fun _ => k.tests.source _)
    (fun _ => k.tests.source _) ⟨Pasting.identity _,.refl _,.refl _⟩ e _)

end Thicken

end
end WeakUnits.Theta.Positive.PureSite
