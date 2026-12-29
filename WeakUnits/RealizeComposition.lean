module
public import WeakUnits.RealizeHomObjects

@[expose] public section

/-! # Associativity and strict units descend from the representing shapes -/
namespace WeakUnits.StrictTower
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n : Nat} {X Y Z T : V.Obj} {x y z : (theta n).Obj}

open ArrowFibre
variable {P : Tests V n} {E : Interval.Enriched (theta n)}

namespace HomFamily
variable (M : HomFamily P E) {a b c d : E.Obj}

variable (h : P.Dense)

theorem show_id (x : (theta n).Obj) (a : E.Obj) :
    M.showAt ((M.graph h).identity (P.shape x) a) = unit E a x :=
  (congrArg M.showAt (h.lift_app (M.units a) (V.bang (P.shape x)))).trans (M.show_name _)

theorem show_mul (f : V.Hom (P.shape x) (M.hom a b)) (g : V.Hom (P.shape x) (M.hom b c)) :
    M.showAt ((M.graph h).mul f g) = mul E (M.showAt f) (M.showAt g) := by
  refine (congrArg M.showAt (h.lift_app (M.composition a b c) (V.join f g))).trans ?_
  change M.showAt (M.name (mul E (M.showAt (V.mul (V.join f g) (V.fst _ _)))
    (M.showAt (V.mul (V.join f g) (V.snd _ _))))) = _
  rw [M.show_name, V.first, V.second]

def category : Enriched V where
  toGraph := M.graph h
  left f := by
    apply h.probe
    intro x u
    rw [(M.graph h).pre_mul, (M.graph h).pre_id]
    apply M.inject
    erw [M.show_mul, M.show_id, ArrowFibre.left]
  right f := by
    apply h.probe
    intro x u
    rw [(M.graph h).pre_mul, (M.graph h).pre_id]
    apply M.inject
    erw [M.show_mul, M.show_id, ArrowFibre.right]
  assoc f g k := by
    apply h.probe
    intro x u
    simp only [(M.graph h).pre_mul]
    apply M.inject
    erw [M.show_mul, M.show_mul, M.show_mul, M.show_mul, ArrowFibre.assoc]

end HomFamily
end
end WeakUnits.StrictTower
