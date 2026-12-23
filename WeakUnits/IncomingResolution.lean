module
public import WeakUnits.IncomingStrings
public import WeakUnits.ConeComponents
public import WeakUnits.LimitLifting

@[expose] public section

/-! # A split pointwise equivalence to the diagram of slice limits -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J : Category.{0,0}} {a b c : J.Obj} {n k m : Nat}

namespace Incoming
variable (P : Diagram J)

abbrev over (b : J.Obj) := P.reindex (dom b)

theorem congr (x : Cone (over P b) (simplex n)) {p q : String (index b) m}
    (u : Arrow m n) (h : p = q) : HEq (x.val p u) (x.val q u) := by
  subst q
  rfl

def resolution : Diagram J where
  obj b := (over P b).limit
  res f := (over P _).restrict (post f)
  unit x := Cone.ext fun p u => eq_of_heq (congr P x u (congrArg p.post (post_id _)))
  comp f g x := Cone.ext fun p u => eq_of_heq (congr P x u (congrArg p.post (post_mul f g)))

def insert (b : J.Obj) : Map (P.obj b) ((resolution P).obj b) where
  app t :=
    { val := fun p u => (P.res p.first.arrow).app ((P.obj b).act u t)
      natural := fun v p u => ((P.res p.first.arrow).natural v _).symm.trans
        ((congrArg (P.res p.first.arrow).app ((P.obj b).comp v u t)).trans
          ((congrArg (fun i => (P.res i).app ((P.obj b).act (v.comp u) t))
            (p.front v).property.symm).trans (P.comp _ _ _).symm)) }
  natural v t := Cone.ext fun p u => congrArg (P.res p.first.arrow).app ((P.obj b).comp u v t)

def unit : P.NatMap (resolution P) where
  val := insert P
  natural f t := Cone.ext fun p u => (congrArg (P.res p.first.arrow).app
    ((P.res f).natural u t).symm).trans (P.comp _ _ _)

def project (b : J.Obj) : Map ((resolution P).obj b) (P.obj b) := (over P b).eval (last b)

theorem retract (x : (P.obj b).obj n) :
    (project P b).app ((insert P b).app x) = x :=
  (P.unit _).trans ((P.obj b).ident x)

theorem weak (b : J.Obj) : HEquiv (insert P b) := by
  refine ⟨project P b,.of_eq (Map.ext (retract P)),?_⟩
  refine .trans (.of_eq ?_) (.symm (.step ((terminal b).homotopy (over P b))))
  exact Map.ext fun x => Cone.ext fun p u =>
    congrArg (P.res p.first.arrow).app
      ((x.natural u (String.const (last b) _) (Arrow.ident _)).trans (P.unit _))

theorem mono (b : J.Obj) (n) : Function.Injective (@(insert P b).app n) := by
  intro x y e
  exact (retract P x).symm.trans ((congrArg (project P b).app e).trans (retract P y))

end Incoming
end WeakUnits.Bar
