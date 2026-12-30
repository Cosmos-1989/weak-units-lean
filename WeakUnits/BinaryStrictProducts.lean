module
public import WeakUnits.LowerTriangleProducts
public import WeakUnits.StrictHorizontalProduct

@[expose] public section

/-! # Triangles for actual enriched composition and the inclusion of a hom object -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site Theta.Collapse Theta.Collapse.Wreath Theta.Strings
noncomputable section
variable {V : Cartesian} {n : Nat} {A : Enriched V} {a b c : A.Obj}
    {D : Description V n} {F : Family V} {x : (theta n).Obj}

namespace Reading
variable (R : Reading D x F)

def suspendAt (D : Description V n) (A : Enriched V) (a b : A.Obj) :
    NatMap (D.tests.nerve (A.hom a b))
      (homs (C := theta n) ((D.tests.step D.dense).tests.nerve A)) :=
  let e : NatMap (D.tests.nerve (A.hom a b)) (D.tests.columns A).hom :=
    ⟨fun f => D.tests.col A (a := a) (b := b) f, fun _ _ => rfl⟩
  (e.seq (arrowIso (D.tests.columns A)).inv).seq
    (((D.tests.step D.dense).comparison A).inv.pull (suspension (theta n)))

def slotName (A : Enriched V) (u : Slot F A) :
    ((D.tests.step D.dense).tests.nerve A).obj (susp x) :=
  @Reading.name (next V) (n+1) A _ _ _ R.suspended u

theorem suspend_name (s : F.obj (A.hom a b)) :
    (suspendAt D A a b).app (x := x) (R.name s) =
      R.slotName A ⟨a,b,s⟩ := rfl

theorem triangle (R : Reading D x F) (p : Pairing F) (s : F.obj (A.hom a b)) (t : F.obj (A.hom b c)) :
    Triangle (C := theta n) ((D.tests.step D.dense).tests.nerve A) x
      (R.slotName A ⟨a,b,s⟩)
      (R.slotName A ⟨b,c,t⟩)
      (R.slotName A ⟨a,c,horizontal p s t⟩) := by
  let B := D.tests.columns A
  let u := D.tests.col A (R.name s)
  let v := D.tests.col A (R.name t)
  have h : B.mul u v = R.label (A := A) ⟨a,c,horizontal p s t⟩ :=
    (D.tests.combine_col _ _ _).trans
      (congrArg (D.tests.col A) (name_mul R p s t).symm)
  have f := pair_value (A := B) (x := x) (p := u) (q := v) rfl
  rw [h] at f
  exact f.map ((D.tests.step D.dense).comparison A).inv

end Reading

end
end WeakUnits.StrictTower.Globes
