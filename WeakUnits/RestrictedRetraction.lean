module
public import WeakUnits.RelativeRetraction

@[expose] public section

/-! # Restricting a stationary deformation to any union of fibres -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

open Track
namespace Degeneracy
variable {d : Map Y X} {p : Map X Z} {r : Map X Y} {e : Map B A} {s : Map A B}
    {i : Map A X} {j : Map B Y}

noncomputable section
variable (H : Deform d r p) (w : Full i p) (sq : Square i j d r e s)

def restrict : PartialMap (line (inverseImage i d.saturation)) A where
  val t a := (w.includeFibre t.1 _ (H.still (i.app t.1) a t.2)).choose
  natural := by
    intro m n u t a
    apply w.mono
    have b : (inverseImage i d.saturation).has (A.act u t.1) :=
      (inverseImage i d.saturation).stable u a
    refine (w.includeFibre (A.act u t.1) _
      (H.still (i.app (A.act u t.1)) b (u.comp t.2))).choose_spec.trans ?_
    have r := (w.includeFibre t.1 _ (H.still (i.app t.1) a t.2)).choose_spec
    refine Eq.trans ?_ ((i.natural u _).trans (congrArg (X.act u) r)).symm
    refine Eq.trans ?_ (H.run.natural u (i.app t.1,t.2) a)
    exact H.run.val_eq _ _ (Prod.ext (i.natural u t.1) rfl)

theorem eval (x : A.obj n) (a : (inverseImage i d.saturation).has x) (t : Arrow n 1) :
    i.app ((restrict H w).val (m := n) (x,t) a) = H.run.val (m := n) (i.app x,t) a :=
  (w.includeFibre x _ (H.still (i.app x) a t)).choose_spec

include sq in
theorem start (x : A.obj n) (a : (inverseImage i d.saturation).has x) :
    (along (restrict H w) 0).val x a = e.app (s.app x) :=
  w.mono _ ((eval H w x a _).trans ((H.start _ _).trans
    ((congrArg d.app (sq.back x).symm).trans (sq.down _).symm)))

theorem finish (x : A.obj n) (a : (inverseImage i d.saturation).has x) :
    (along (restrict H w) 1).val x a = x :=
  w.mono _ ((eval H w x a _).trans (H.finish _ _))

include sq in
theorem fixed (x : B.obj n) (a : (inverseImage i d.saturation).has (e.app x)) (t : Arrow n 1) :
    (restrict H w).val (m := n) (e.app x,t) a = e.app x := by
  apply w.mono
  refine (eval H w _ a _).trans (Eq.trans ?_ ((H.fixed (j.app x) t).trans (sq.down x).symm))
  exact H.run.val_eq _ _ (Prod.ext (sq.down x) rfl)

include H w sq in
theorem from_saturation (x : A.obj n) (a : d.saturation.has (i.app x)) :
    e.saturation.has x := by
  have h : e.saturation.has ((along (restrict H w) 0).val x a) :=
    (start H w sq x a).symm ▸ e.sat _
  have y := Track.sat (restrict H w) x a h (const 1 n)
  exact (finish H w x a) ▸ y
end
end Degeneracy
end WeakUnits.Pasting
