module
public import WeakUnits.StringUnitCriterion

@[expose] public section

/-! # Detecting both inverse witnesses by the components in degrees zero, one and three -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}
open Prolong
open Prolong.Full (rows)
open Pasting (TrivialFibration)
variable {X Y Z : Pre (delta C)}
open Prolong.Full.InnerIndex (lane laneMap)
open Theta.Direct.Grid (Global)
open Ordinary (Change Zigzag)

open Pasting (WeakMap KanTest Sub)
open Prolong.Full (axis identityAt side AxisComplete axis_transport axis_natural)
namespace Inverses
open Pasting.ComponentsOf (Closed Preserves cut image_zero saturated move_image)
open OverConstant.Outer (source source_identity)
open Strings (endpoints)

variable (p : Transform X Y)

abbrev atLevel (p : Transform X Y) (m : Nat) : Map (axis X m) (axis Y m) :=
  p.val (m,C.pt)

theorem mapped_side (s : (axis X 3).obj 0) (t : (axis Y 3).obj 0)
    (u : (axis Y 3).cls ((atLevel p 3).app s) = (axis Y 3).cls t)
    (i j : Nat) (b : i ≤ j) (c : j ≤ 3) :
    (axis Y 1).cls ((atLevel p 1).app ((side X i j b c).app s)) =
      (axis Y 1).cls ((side Y i j b c).app t) :=
  (congrArg (axis Y 1).cls (p.natural (x := (1,C.pt)) (y := (3,C.pt))
    (endpoints i j b c,C.unit C.pt) s)).trans (congrArg (side Y i j b c).components u)

variable (a : KanTest (atLevel p 0)) (b : KanTest (atLevel p 1))
include a b

theorem units_iff {x : (axis X 1).obj 0} {y : (axis Y 1).obj 0}
    (e : (axis Y 1).cls ((atLevel p 1).app x) = (axis Y 1).cls y) :
    (identityAt X).saturation.has x ↔ (identityAt Y).saturation.has y := by
  rw [image_zero,image_zero]
  constructor
  · rintro ⟨z,r⟩
    exact ⟨(atLevel p 0).app z,(congrArg (axis Y 1).cls (axis_natural p z).symm).trans
      ((congrArg (atLevel p 1).components r).trans e)⟩
  rintro ⟨v,r⟩
  obtain ⟨z,l⟩ := a.onto v
  exact ⟨z,b.one ((congrArg (axis Y 1).cls (axis_natural p z)).trans
    ((congrArg (identityAt Y).components l).trans (r.trans e.symm)))⟩

theorem witness_iff {s : (axis X 3).obj 0} {t : (axis Y 3).obj 0}
    (u : (axis Y 3).cls ((atLevel p 3).app s) = (axis Y 3).cls t) :
    Witness X s ↔ Witness Y t :=
  and_congr (units_iff p a b (mapped_side p s t u 0 2 _ _))
    (units_iff p a b (mapped_side p s t u 1 3 _ _))

theorem inverse_iff (c : KanTest (atLevel p 3)) (x : (axis X 1).obj n) :
    (arrows Y).has ((atLevel p 1).app x) ↔ (arrows X).has x := by
  constructor
  · rintro ⟨t,h,e⟩
    obtain ⟨s,u⟩ := c.onto t
    refine ⟨s,(witness_iff p a b u).mpr h,?_⟩
    let z := (axis X 1).act (Arrow.pick 0) x
    exact b.one (x := (middle X).app s) (y := z)
      ((mapped_side p s t u 1 2 _ _).trans (e.trans ((atLevel p 1).quotient_natural _)))
  rintro ⟨s,h,e⟩
  exact ⟨(atLevel p 3).app s,(witness_iff p a b rfl).mp h,
    (mapped_side p s _ rfl 1 2 _ _).symm.trans
      ((congrArg (atLevel p 1).components e).trans ((atLevel p 1).quotient_natural _).symm)⟩

end Inverses
end
end WeakUnits.Theta.Positive.Rect.Algebra
