module
public import WeakUnits.ColumnFunctors

@[expose] public section

/-! # Recovering maps of hom objects by density -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

namespace Tests
variable (P : Tests V n) {A B C : Enriched V}

variable (H : Interval.Enriched.Functor (P.columns A) (P.columns B))

def objectMap (a : A.Obj) : B.Obj := H.obj a

def arrowMap : NatMap (Arrow.total (P.family A)) (Arrow.total (P.family B)) := H.hom

def readArrow {a b : A.Obj} (f : V.Hom (P.shape x) (A.hom a b)) :
    V.Hom (P.shape x) (B.hom (P.objectMap H a) (P.objectMap H b)) :=
  ((P.arrowMap H).app (P.col A f)).get (H.src _) (H.dst _)

theorem readArrow_spec {a b : A.Obj} (f : V.Hom (P.shape x) (A.hom a b)) :
    P.col B (P.readArrow H f) = (P.arrowMap H).app (P.col A f) := Arrow.pack _ _ _

def familyMap (a b : A.Obj) : NatMap (P.nerve (A.hom a b))
    (P.nerve (B.hom (P.objectMap H a) (P.objectMap H b))) where
  app := P.readArrow H
  natural := by
    intro x y u f
    apply Arrow.inj (F := P.family B) (a := P.objectMap H a) (b := P.objectMap H b)
    exact (P.readArrow_spec H _).trans (((P.arrowMap H).natural u (P.col A f)).trans
      (congrArg (Arrow.res u) (P.readArrow_spec H f)).symm)

variable (d : P.Dense)

def recoveredHom (a b : A.Obj) : V.Hom (A.hom a b)
    (B.hom (P.objectMap H a) (P.objectMap H b)) :=
  d.lift (P.familyMap H a b)

theorem recovered_spec {a b : A.Obj} (f : V.Hom (P.shape x) (A.hom a b)) :
    P.col B (V.mul f (P.recoveredHom H d a b)) = (P.arrowMap H).app (P.col A f) :=
  (congrArg (P.col B) (d.lift_app (P.familyMap H a b) f)).trans (P.readArrow_spec H f)

theorem column_unit (a : A.Obj) (x : (theta n).Obj) :
    V.mul (A.identity (P.shape x) a) (P.recoveredHom H d a a) =
      B.identity (P.shape x) (P.objectMap H a) :=
  Arrow.inj (F := P.family B) ((P.recovered_spec H d _).trans (H.unit a))

theorem column_mul {a b c : A.Obj} (f : V.Hom (P.shape x) (A.hom a b))
    (g : V.Hom (P.shape x) (A.hom b c)) :
    V.mul (A.mul f g) (P.recoveredHom H d a c) =
      B.mul (V.mul f (P.recoveredHom H d a b)) (V.mul g (P.recoveredHom H d b c)) := by
  apply Arrow.inj (F := P.family B) (a := P.objectMap H a) (b := P.objectMap H c)
  refine (P.recovered_spec H d _).trans ?_
  refine (congrArg (P.arrowMap H).app (P.combine_col A f g)).symm.trans ?_
  have m := H.mul (a := P.col A f) (b := P.col A g) rfl
  refine m.trans ?_
  exact (congr (congrArg (P.combine B) (P.recovered_spec H d f).symm)
    (P.recovered_spec H d g).symm).trans (P.combine_col B _ _)

end Tests
end
end WeakUnits.StrictTower
