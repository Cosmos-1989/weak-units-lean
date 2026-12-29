module
public import WeakUnits.FamiliesOverConstant
public import WeakUnits.SplitTupleFibres

@[expose] public section

/-! # Injectivity over the constant space of labels for every normalized row -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Simp Map KanObject KanFibration Arrow HEquiv SimpIso)
open Entire (represented)
open Entire.Saturation (rep)
noncomputable section
namespace OverConstant
variable {C : Cat} {W X Y : Pre C} {S K L : Simp} {x y : C.Obj} {n m : Nat}
open Normalize (constant)

namespace SplitRow
open Prolong.Full (rows)
open Prolong.Full.InnerIndex (lane laneMap)
variable {T : Pre (delta C)} (h : InjectiveFibrant T) (m : Nat)

def projection (T : Pre (delta C)) (m : Nat) :
    Transform (lane (Split.obj T) m) (constant C (Power (Split.centre T) m)) where
  val x := (Split.project T).val (m,x)
  natural _ _ := rfl

def vertex (T : Pre (delta C)) {m} (j : Fin (m+1)) :
    Transform (constant C (Power (Split.centre T) m)) (lane T 0) where
  val x := (Pasting.Families.atCoord _ j).thenMap ((lane T 0).act (C.last x))
  natural f t := (Prolong.Fixed.constant_compat (R := rows T) f (t j)).symm

theorem over (T : Pre (delta C)) {m} (j : Fin (m+1)) :
    (projection T m).thenMap (vertex T j) =
      (laneMap (Split.forget T) m).thenMap (Tuple.atVertex T j) :=
  Transform.ext fun _ _ t => (congrFun t.meet j).symm

include h in
theorem injective : Bisimplex.Injective (projection T m) := by
  intro A B i mono v a b e
  have s (j : Fin (m+1)) :
      i.thenMap (b.thenMap (vertex T j)) =
        (a.thenMap (laneMap (Split.forget T) m)).thenMap (Tuple.atVertex T j) :=
    (congrArg (fun f => Transform.thenMap f (vertex T j)) e.symm).trans
      (congrArg a.thenMap (over T j))
  obtain ⟨g,l,r⟩ := Tuple.lift_nodes h i mono v
    (a.thenMap (laneMap (Split.forget T) m)) _ s
  let w : Transform B (lane (Split.obj T) m) :=
    { val := fun x => Pasting.Fork.pair (g.val x) (b.val x)
        (fun t => funext fun j => SmallObject.apply_eq (x := x) (r j) t)
      natural := fun f t => Pasting.Fork.Pair.ext (g.natural f t) (b.natural f t) }
  exact ⟨w,Transform.ext fun x _ t => Pasting.Fork.Pair.ext
    (SmallObject.apply_eq (x := x) l t) (SmallObject.apply_eq (x := x) e.symm t),rfl⟩

def family (h : InjectiveFibrant T) (m : Nat) :
    Family (lane (Split.obj T) m) (Power (Split.centre T) m) where
  proj := projection T m
  kan x := Split.projection_kan h (m,x)
  action r d e := action_kan r _ (injective h m) d e

theorem fibre_eq (s : Tuple.Points T m) :
    (family h m).fibre s = Bundle.fibre (Split.family h) s := rfl

end SplitRow

end OverConstant
end
end WeakUnits.Theta.Positive.Rect.Algebra
