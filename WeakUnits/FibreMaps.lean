module
public import WeakUnits.FibreArrows
public import WeakUnits.FiniteRealization

@[expose] public section

/-! # Strict action of maps on the standalone fibres and the realized comparison square -/
namespace WeakUnits.Cells.Native.Shift
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
noncomputable section
variable {C : Type} {n e v : Nat} {T : Signature C e v} {V : Tower v T n}
    {r : V.Recursive} {b : e+n ≤ v} {a : C} {X Y : Model n}
variable {D E : Type} {g k u w : Nat} {R : Signature D g w} {S : Signature E k u}
    {W : Tower w R n} {Z : Tower u S n} {c : D} {d : E}
    (r : V.Recursive) (b : e+n ≤ v) (s : W.Recursive) (h : g+n ≤ w)
    (p : Marking.Hom (V.marks a) (W.marks c))
def transfer : Arrow (model V r b a) (model W s h c) :=
  lift s h ((includeAt r b a).seq p)

theorem transfer_view :
    view (transfer r b s h p) = (includeAt r b a).seq p := view_lift _ _ _

theorem apply_transfer (u : Arrow X (model V r b a)) :
    view (u.seq (transfer r b s h p)) = (view u).seq p := by
  rw [view_seq,transfer_view]
  rfl

theorem transfer_id :
    transfer r b r b (Marking.Hom.unit (V.marks a)) = Globular.Arrow.id _ := by
  apply view_inj
  rw [transfer_view]
  apply Marking.Hom.ext
  apply Mor.ext
  intro t m x
  change _ = (fibreIso V b a).to t PUnit.unit
    (((Globular.Arrow.id (model V r b a)).read.onNerve.atShape t).val PUnit.unit x)
  rw [Globular.Arrow.read_id]
  exact congrArg ((fibreIso V b a).to t PUnit.unit)
    (Tower.Strict.app_id (model V r b a).val t _ x).symm

theorem transfer_comp (l : Z.Recursive) (j : k+n ≤ u)
    (q : Marking.Hom (W.marks c) (Z.marks d)) :
    (transfer r b s h p).seq (transfer s h l j q) = transfer r b l j (p.seq q) := by
  apply view_inj
  rw [apply_transfer,transfer_view,transfer_view]
  rfl

theorem realized_transfer :
    (transfer r b s h p).send.thenMap (compare h c s) =
      (compare b a r).thenMap (Realization.send p) := by
  exact (Realization.send_comp (Decoding.marked (transfer r b s h p))
    (includeAt s h c)).symm.trans ((congrArg Realization.send
      (transfer_view r b s h p)).trans (Realization.send_comp (includeAt r b a) p))

end
end WeakUnits.Cells.Native.Shift
