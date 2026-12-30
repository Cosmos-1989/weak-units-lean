module
public import WeakUnits.FourDimensionalCollapse
public import WeakUnits.FreeCollapseTest

@[expose] public section

/-! # A site-level test for the comparison of factorizations -/
namespace WeakUnits.Theta.GlobularTest
open Site Collapse
noncomputable section
variable {C D : Cat}
/-- A comparison of the categories of factorizations before imposing
any restriction on their first maps. The final two clauses test both
equations of a morphism, for arbitrary presheaves and labels. -/
structure ProjectionTest (S : Support C) (T : Support D) (R : Reduction D C) : Prop where
  full : FullyFaithful R.i
  injective : Function.Injective R.i.obj
  split : ∀ x, Split (R.projection x)
  globe : ∀ y, T.globe (R.i.obj y) ↔ S.globe y
  active : ∀ {y z} (g : C.hom y z), T.active (R.i.map g) ↔ S.active g
  expand : ∀ {x y} (f : C.hom (R.r.obj x) y),
    R.toHigher (x := x) f = D.mul (R.projection x) (R.i.map f)
  detects : ∀ {x y} (f : C.hom (R.r.obj x) y), Split (R.toHigher (x := x) f) ↔ Split f
  reduced : ∀ (X : SetPre C) {y} (b : X.obj y),
    Nondegenerate T (X.pull R.r) (x := R.i.obj y) (X.res (R.counit y) b) ↔
      Nondegenerate S X b
  shapes : ∀ (X : SetPre C) {u} (a : (X.pull R.r).obj u),
    Nondegenerate T (X.pull R.r) a → ∃ y, R.i.obj y = u
  labels : ∀ (X : SetPre C) (y) (c : (X.pull R.r).obj (R.i.obj y)),
    ∃ b : X.obj y, X.res (R.counit y) b = c ∧ ∀ d, X.res (R.counit y) d = c → d = b
  read : ∀ (X : SetPre C) {x y} (f : C.hom (R.r.obj x) y) (b : X.obj y),
    (X.pull R.r).res (R.toHigher (x := x) f) (X.res (R.counit y) b) = X.res f b
  maps : ∀ {x y z} (f : C.hom (R.r.obj x) y) (g : C.hom (R.r.obj x) z) (t : C.hom y z),
    D.mul (R.toHigher (x := x) f) (R.i.map t) = R.toHigher (x := x) g ↔ C.mul f t = g
  triangles : ∀ (X : SetPre C) {y z} (t : C.hom y z) (b : X.obj y) (c : X.obj z),
    (X.pull R.r).res (R.i.map t) (X.res (R.counit z) c) = X.res (R.counit y) b ↔
      X.res t c = b

theorem projection (n : Nat) :
    ProjectionTest (Support.thetaSystem n) (Support.thetaSystem (n+1)) (Reduction.top n) where
  full := Reduction.inclusion n
  injective := Ambient.injective n
  split := Reduction.projection_split n
  globe := Reduction.included_globe n
  active := GlobeFaces.include_active n
  expand := Dimension.Projected.expand
  detects := Dimension.Projected.split
  reduced _ := Dimension.Projected.label
  shapes _ := Dimension.lower_shape
  labels X y c := by
    let e := Reduction.restricted (Reduction.inclusion n) X
    exact ⟨e.inv.app c,e.right c,fun d h => (e.left d).symm.trans (congrArg e.inv.app h)⟩
  read _ := Dimension.Projected.read
  maps f g t := by
    let R := Reduction.top n
    rw [Dimension.Projected.post]
    exact ⟨fun h => (R.lower _).symm.trans ((congrArg R.toLower h).trans (R.lower _)),
      congrArg R.toHigher⟩
  triangles X := Fibre.commutes (Reduction.restricted (Reduction.inclusion n) X)

/-- The shape projection in all dimensions, normalized by its
action on each slot of a wreath shape. -/
theorem projection_test :
    ∃ (C : Nat → Cat) (S : ∀ n, Support (C n))
      (w : ∀ n, Coordinates (S n) (S (n+1))) (r : ∀ n, Reduction (C (n+1)) (C n)),
      (∀ x : (C 0).Obj, x = (C 0).pt) ∧ (S 0).globe (C 0).pt ∧
      (∀ {x y} (f : (C 0).hom x y), (S 0).active f ∧ (S 0).inert f) ∧
      (∀ n, (C (n+1)).pt = (w n).form (columnRow (C n).pt 0)) ∧
      (∀ n, (S n).size (C n).pt = 0) ∧
      (∀ n X, (S (n+1)).size ((w n).form X) = Support.Wreath.size (S n) X) ∧
      ((r 0).i.obj (C 0).pt = (C 1).pt) ∧
      (∀ n X, (r (n+1)).i.obj ((w n).form X) = (w (n+1)).form ((r n).i.onShape X)) ∧
      (∀ n X, (r (n+1)).r.obj ((w (n+1)).form X) = (w n).form ((r n).r.onShape X)) ∧
      ∀ n, ProjectionTest (S n) (S (n+1)) (r n) := by
  refine ⟨theta,Support.thetaSystem,coordinates,Reduction.top,fun _ => rfl,trivial,
    fun _ => ⟨trivial,trivial⟩,fun _ => rfl,?_,fun _ _ => rfl,rfl,fun _ _ => rfl,
    fun _ _ => rfl,projection⟩
  intro n
  cases n <;> rfl

end
end WeakUnits.Theta.GlobularTest
