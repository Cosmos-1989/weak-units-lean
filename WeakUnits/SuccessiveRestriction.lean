module
public import WeakUnits.SuccessiveChoice

@[expose] public section

/-! # Exact values of the comparison induced from the underlying globular category -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction.Successive
open Theta Theta.Site Theta.Positive
open Rect.Multi (truncated)
open Rezk.Kan Tamsamani Transfer
open Ordinary (Relative RelFun)
open Cells.Native.Globular (Display recursive)
open Realization (Pointwise)
noncomputable section
variable {n : Nat} {A B C : Category n}
open MG.Edges (Assignment Prescribes)
variable {P : presentations n}
open Cells.Native.Globular
namespace Restriction
variable {Q : Realized.Chosen (n+1)} (M : Realized.Assigned Q) (T : Realized.Lift Q)
abbrev restrict (Q : Realized.Chosen (n+1)) : presentations n := fun A => Q (built A)

def arrows : Assigned (restrict Q) := M.reindex (reverse n)
def transport : Lift (restrict Q) := T.reindex (reverse n) (identities n)

theorem labels (h : Realized.ByLabels M) : ByLabels (arrows M) :=
  fun F => h (onFunctor F)

theorem exact_edges (h : Prescribes T M) : Prescribes (transport T) (arrows M) :=
  h.reindex (reverse n) (identities n) T M

theorem component (A B : Category n) :
    (transport T).action A B =
      (MG.action (reverse n) (identities n) (Globular.identities (n+1)) A B).comp
        (T.action (built A) (built B)) :=
  T.reindex_action (reverse n) (identities n) A B

theorem strict (F : Functor A B) :
    (transport T).image (a := A) (b := B) F =
      T.image (a := built A) (b := built B) (onFunctor F) :=
  T.reindex_image (reverse n) (identities n) (x := A) (y := B) F

theorem change_of_lift (U : Lift (restrict Q)) (A B : Category n) :
    Homotopic (U.action A B)
      ((MG.action (reverse n) (identities n) (Globular.identities (n+1)) A B).comp
        (T.action (built A) (built B))) := by
  exact (U.action_independent (transport T) A B).trans
    (by rw [component T A B]; exact .refl _)
end Restriction

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction.Successive
