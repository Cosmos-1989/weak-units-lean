module
public import WeakUnits.SelectorTable

@[expose] public section

/-! # Strict left and right tests for a selected component -/
namespace WeakUnits.Theta.Positive
open Site
open Disks (globes)
open Realization (realize insert send Pointwise send_comp)
open Pasting (HEquiv)
open Pasting.Translation (IsPoint Test product_test flip)
open Rect.Prolong.Tables
open Rect.Prolong.Tables.MarkedTable
open Unital.Extension.Pin (unitStep)
noncomputable section
namespace Selector
open Assembly (pairMarks)
variable {n : Nat} {I J : Type} {P : J → Space (site n)}
  {A : ∀ j, Marking (globes n) (P j)} {q : I → I → J}
  {x y z : I} {R V : Space (site n)}
  {M : Marking (globes n) R} {N : Marking (globes n) V}

variable (D : MarkedTable A q) (k : ProductCompatible A)
  {u : UnitAt A q x} {p : ((realize M).obj (theta n).pt).obj 0}
  (f : Marking.Hom M (A (q x x)))

def Selects (f : Marking.Hom M (A (q x x))) (p : ((realize M).obj (theta n).pt).obj 0)
    (u : UnitAt A q x) : Prop :=
  ((H A q x x).obj (theta n).pt).cls (((send f).val _).app p) =
    ((H A q x x).obj (theta n).pt).cls u

theorem selected (a : Selects (A := A) (q := q) (x := x) f p u) (t : (theta n).Obj) :
    ((H A q x x).obj t).cls (((send f).val t).app (extend M p t)) =
      ((H A q x x).obj t).cls (liftUnit (A := A) (q := q) (x := x) t u) := by
  unfold extend
  rw [(send f).natural]
  exact congrArg ((H A q x x).act ((theta n).last t)).components a

def leftAction (x y : I) (f : Marking.Hom M (A (q x x))) :=
  compose D x x y f (Marking.Hom.unit (A (q x y)))

def rightAction (y x : I) (f : Marking.Hom M (A (q x x))) :=
  compose D y x x (Marking.Hom.unit (A (q y x))) f

include k

theorem left_test (a : Selects (A := A) (q := q) (x := x) f p u)
    (h : Point M) (b : Compatible M (A (q x y))) (t : (theta n).Obj) :
    Test ((D.fst x x y).val t) ((D.snd x x y).val t) ((D.out x x y).val t)
      (liftUnit (A := A) (q := q) (x := x) t u) ↔
    HEquiv ((send (leftAction D x y f)).val t) := by
  let g := Marking.Hom.unit (A (q x y))
  have v := lift_snd (x := x) (y := x) (z := y) D f g
  unfold g at v
  rw [Realization.send_unit] at v
  unfold leftAction
  rw [← lift_out]
  refine product_test (D.binary k x x y t) _ ((send (first M (A (q x y)))).val t)
    ((send f).val t) (extend M p t) (h t) (selected f a t) ?_ ?_
  · exact congrArg (fun l => Transform.val l t) (lift_fst (x := x) (y := x) (z := y) D f g)
  · have e := congrArg (fun l => Transform.val l t) v
    exact (congrArg (fun w => HEquiv (Pasting.Coordinates.joint
      ((send (first M (A (q x y)))).val t) w)) e).mpr (b.pair t)

theorem right_test (a : Selects (A := A) (q := q) (x := x) f p u)
    (h : Point M) (b : Compatible (A (q y x)) M) (t : (theta n).Obj) :
    Test ((D.snd y x x).val t) ((D.fst y x x).val t) ((D.out y x x).val t)
      (liftUnit (A := A) (q := q) (x := x) t u) ↔
    HEquiv ((send (rightAction D y x f)).val t) := by
  let g := Marking.Hom.unit (A (q y x))
  have v := lift_fst (x := y) (y := x) (z := x) D g f
  unfold g at v
  rw [Realization.send_unit] at v
  unfold rightAction
  rw [← lift_out]
  refine product_test (flip (D.binary k y x x t)) _ ((send (second (A (q y x)) M)).val t)
    ((send f).val t) (extend M p t) (h t) (selected f a t) ?_ ?_
  · exact congrArg (fun l => Transform.val l t) (lift_snd (x := y) (y := x) (z := x) D g f)
  · have e := congrArg (fun l => Transform.val l t) v
    exact (congrArg (fun w => HEquiv (Pasting.Coordinates.joint
      ((send (second (A (q y x)) M)).val t) w)) e).mpr (flip (b.pair t))

end Selector
end
end WeakUnits.Theta.Positive
