module
public import WeakUnits.ConeComponents

@[expose] public section

/-! # A strictly compatible family as a point in the homotopy limit -/

namespace WeakUnits.Bar.Diagram
open Ordinary Pasting
variable {J : Category.{0,0}} (P : Diagram J)

structure SectionAt where
  value : ∀ x, (P.obj x).obj 0
  comm : ∀ {x y} (s : J.Hom x y), (P.res s).app (value y) = value x

variable {P} (v : SectionAt P)

def SectionAt.point : P.limit.obj 0 where
  val {n} p _ := (P.obj p.first).constant (v.value p.first) n
  natural {m n} u p t := by
    rw [Simp.constant_natural]
    refine Eq.trans ?_ ((P.res (p.front u)).natural (Arrow.drop m) (v.value _)).symm
    exact congrArg (fun z => (P.obj p.first).constant z m) (v.comm (p.front u)).symm

theorem SectionAt.evaluate (x : J.Obj) : (P.eval x).app v.point = v.value x :=
  (P.obj x).constant_zero _

end WeakUnits.Bar.Diagram
