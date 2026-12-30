module
public import WeakUnits.NaturalProductInverse

@[expose] public section

/-! # Both translations use the same natural inverse of the product comparison -/
namespace WeakUnits.Theta.Positive.RealizedProduct
open Pasting (Arrow HEquiv Homotopic)
open Pasting.Translation (hold evaluate flip cancel)
open Pasting.Coordinates (joint)
open Rect.Direct (component)
noncomputable section
variable {C : Cat} {X Y Z W : Pre C} {p : Transform W X} {q : Transform W Y}

variable (a : Inverse (p.pair q)) (r : Transform W Z)

def multiplication : Transform (X.prod Y) Z := a.map.thenMap r

def left (x : (X.obj C.pt).obj 0) : Transform Y Z :=
  ((fixed Y x).pair (Transform.id _)).thenMap (multiplication a r)

def right (y : (Y.obj C.pt).obj 0) : Transform X Z :=
  ((Transform.id _).pair (fixed X y)).thenMap (multiplication a r)

theorem recovers : (W.maps Z).cls ((p.pair q).thenMap (multiplication a r)).plain =
    (W.maps Z).cls r.plain :=
  congrArg (r.out W).components a.left

theorem agrees_left (x : (X.obj C.pt).obj 0) (t : C.Obj)
    (e : HEquiv (joint (p.val t) (q.val t))) :
    Homotopic ((left a r x).val t)
      ((evaluate e ((X.act (C.last t)).app x)).thenMap (r.val t)) := by
  let s := joint (hold (Y.obj t) ((X.act (C.last t)).app x)) (Pasting.identity _)
  have b := Rect.Direct.component (p := a.map.thenMap (p.pair q)) (q := Transform.id _) a.right t
  exact (Pasting.Translation.cancel (f := s.thenMap (a.map.val t))
    (g := s.thenMap e.choose) e (((b.pre s).trans (e.choose_spec.2.pre s).symm))).post (r.val t)

theorem agrees_right (y : (Y.obj C.pt).obj 0) (t : C.Obj)
    (e : HEquiv (joint (p.val t) (q.val t))) :
    Homotopic ((right a r y).val t)
      ((evaluate (flip e) ((Y.act (C.last t)).app y)).thenMap (r.val t)) := by
  let s := joint (Pasting.identity _) (hold (X.obj t) ((Y.act (C.last t)).app y))
  let l := joint (hold (X.obj t) ((Y.act (C.last t)).app y)) (Pasting.identity _)
  have b := Rect.Direct.component (p := a.map.thenMap (p.pair q)) (q := Transform.id _) a.right t
  have c := (b.pre s).post (Pasting.Translation.exchange (X.obj t) (Y.obj t)).to
  exact (Pasting.Translation.cancel (f := s.thenMap (a.map.val t))
    (g := l.thenMap (flip e).choose) (flip e) (c.trans ((flip e).choose_spec.2.pre l).symm)).post (r.val t)

end
end WeakUnits.Theta.Positive.RealizedProduct
