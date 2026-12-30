module
public import WeakUnits.FibreComposition

@[expose] public section

/-! # Binary strict composition in the smaller category of recursive models -/
namespace WeakUnits.Cells.Native.Shift
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
noncomputable section
namespace Homs
variable {C : Type} {n e v : Nat} {T : Signature C e v} {L : Layer T}
    {V : Tower v L.next n} {j : e < v} {a : C} {x y z l : L.X a}
    (r : (Tower.step j L V).Recursive) (b : e+1+n ≤ v) {X Y : Model n}
open Cells.Native.Globular.Products

def multiply (x y z : L.X a) :
    Arrow (binary (H r b x y) (H r b y z)) (H r b x z) :=
  compose r b (first _ _) (second _ _)

theorem on_pairs (p : Arrow X (H r b x y)) (q : Arrow X (H r b y z)) :
    (pair p q).seq (multiply r b x y z) = compose r b p q := by
  refine (natural r b (pair p q) (first _ _) (second _ _)).trans ?_
  exact congr (congrArg (compose r b) (projections p q).1) (projections p q).2

theorem associate (p : Arrow X (H r b x y)) (q : Arrow X (H r b y z)) (s : Arrow X (H r b z l)) :
    (pair ((pair p q).seq (multiply r b x y z)) s).seq (multiply r b x z l) =
      (pair p ((pair q s).seq (multiply r b y z l))).seq (multiply r b x y l) := by
  rw [on_pairs,on_pairs,on_pairs,on_pairs]
  exact assoc r b p q s

theorem columns (p : Arrow X (H r b x y)) (q : Arrow X (H r b y z))
    (t : (theta n).Obj) (u : (X.val.system.atShape t).X PUnit.unit) :
    ((view ((pair p q).seq (multiply r b x y z))).map.val t).app (m := 0) u =
      (V.system.atShape t).op (high j x y z)
        (((view p).map.val t).app (m := 0) u) (((view q).map.val t).app (m := 0) u) := by
  rw [on_pairs,value]
  rfl

end Homs
end
end WeakUnits.Cells.Native.Shift
