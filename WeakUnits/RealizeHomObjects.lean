module
public import WeakUnits.ArrowFibre

@[expose] public section

/-! # Representing the individual hom presheaves and their operations -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

open ArrowFibre
variable {P : Tests V n} {E : Interval.Enriched (theta n)}

structure HomFamily (P : Tests V n) (E : Interval.Enriched (theta n)) where
  hom : E.Obj → E.Obj → V.Obj
  iso : ∀ a b, SetIso (P.nerve (hom a b)) (fibre E a b)

namespace HomFamily

def realize (h : P.Dense) (k : StrictSegal (Support.thetaSystem n) E.hom) : HomFamily P E where
  hom a b := (h.presents _ (ArrowFibre.strict E (Strings.theta_constant n) k a b)).choose
  iso a b := (Classical.choice
    (h.presents _ (ArrowFibre.strict E (Strings.theta_constant n) k a b)).choose_spec).symm

variable (M : HomFamily P E) {a b c d : E.Obj}

def showAt (f : V.Hom (P.shape x) (M.hom a b)) : (fibre E a b).obj x :=
  (M.iso a b).to.app f

def name (s : (fibre E a b).obj x) : V.Hom (P.shape x) (M.hom a b) := (M.iso a b).inv.app s

theorem show_name (s : (fibre E a b).obj x) : M.showAt (M.name s) = s :=
  (M.iso a b).right _

theorem name_show (f : V.Hom (P.shape x) (M.hom a b)) : M.name (M.showAt f) = f :=
  (M.iso a b).left _

theorem inject {f g : V.Hom (P.shape x) (M.hom a b)}
    (e : M.showAt f = M.showAt g) : f = g :=
  (M.name_show f).symm.trans ((congrArg M.name e).trans (M.name_show g))

theorem restrict (u : (theta n).hom x y) (f : V.Hom (P.shape y) (M.hom a b)) :
    M.showAt (V.mul (P.on u) f) = (fibre E a b).res u (M.showAt f) :=
  (M.iso a b).to.natural u f

def units (a : E.Obj) : NatMap (P.nerve V.pt) (P.nerve (M.hom a a)) where
  app := fun {x} _ => M.name (unit E a x)
  natural := fun u _ => (congrArg M.name (Subtype.ext (E.id_res u a)).symm).trans
    ((M.iso a a).inv.natural u _)

def composition (a b c : E.Obj) : NatMap (P.nerve (V.pair (M.hom a b) (M.hom b c)))
    (P.nerve (M.hom a c)) where
  app t := M.name (mul E (M.showAt (V.mul t (V.fst _ _))) (M.showAt (V.mul t (V.snd _ _))))
  natural := by
    intro x y u t
    change M.name (mul E (M.showAt (V.mul (V.mul (P.on u) t) (V.fst _ _)))
      (M.showAt (V.mul (V.mul (P.on u) t) (V.snd _ _)))) = _
    erw [V.assoc, V.assoc, M.restrict, M.restrict, ← res_mul]
    exact (M.iso a c).inv.natural _ _

def graph (h : P.Dense) : Graph V where
  Obj := E.Obj
  hom := M.hom
  unit a := h.lift (M.units a)
  compose a b c := h.lift (M.composition a b c)

end HomFamily
end
end WeakUnits.StrictTower
