module
public import WeakUnits.FibreMaps

@[expose] public section

/-! # Detecting DK equivalences on the independently indexed hom objects -/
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
open Realization (Pointwise send)
open Pasting (HEquiv)

theorem comparison (r : V.Recursive) (b : e+n ≤ v) (a : C) : Pointwise (compare b a r) := by
  intro t
  refine HEquiv.of_iso ⟨(compare b a r).val t, (uncompare b a r).val t,?_,?_⟩
  · intro k x
    exact congrArg (fun m => (Transform.val m t).app (m := k) x) (compare_uncompare b a r)
  · intro k x
    exact congrArg (fun m => (Transform.val m t).app (m := k) x) (uncompare_compare b a r)

theorem transfer_dk :
    (transfer r b s h p).read.DK ↔ Pointwise (send p) := by
  refine (Globular.Arrow.criterion _).symm.trans ?_
  have eq := realized_transfer r b s h p
  constructor
  · intro z
    have e : Pointwise ((transfer r b s h p).send.thenMap (compare h c s)) :=
      fun t => (z t).comp (comparison s h c t)
    rw [eq] at e
    exact fun t => HEquiv.cancel_left (comparison r b a t) (e t)
  · intro z
    have e : Pointwise ((compare b a r).thenMap (send p)) :=
      fun t => (comparison r b a t).comp (z t)
    rw [← eq] at e
    exact fun t => HEquiv.cancel_right (comparison s h c t) (e t)

end
end WeakUnits.Cells.Native.Shift
