module
public import WeakUnits.StringInverseComponents

@[expose] public section

/-! # Invariance of the equivalence-arrow test under weak equivalences before fibrant replacement -/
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

theorem src_map (x : (axis X 1).obj n) :
    (atLevel p 0).app ((source X).app x) = (source Y).app ((atLevel p 1).app x) :=
  p.natural (x := (0,C.pt)) (y := (1,C.pt)) (Arrow.pick 0,C.unit C.pt) x

variable (a : KanTest (atLevel p 0)) (b : KanTest (atLevel p 1))
    (c : KanTest (atLevel p 3))
include a b c

theorem inverse_test :
    KanTest (cut (atLevel p 1) (S := arrows X) (T := arrows Y)
      (fun h => (inverse_iff p a b c _).mpr h)) := by
  refine Pasting.ComponentsOf.weak_cut b (closed X) (closed Y)
    (inverse_iff p a b c) ((source X).thenMap (unit X)) ((source Y).thenMap (unit Y)) ?_
  intro n t
  exact (axis_natural p ((source X).app t)).trans (congrArg (identityAt Y).app (src_map p t))

theorem transport : KanTest (unit X) ↔ KanTest (unit Y) := by
  let r := cut (atLevel p 1) (S := arrows X) (T := arrows Y)
    (fun h => (inverse_iff p a b c _).mpr h)
  have w : KanTest r := inverse_test p a b c
  have e : (unit X).thenMap r = (atLevel p 0).thenMap (unit Y) :=
    Map.ext fun t => Subtype.ext (axis_natural p t)
  constructor
  · intro h
    apply KanTest.cancel_left a
    rw [← e]
    exact KanTest.comp h w
  intro h
  apply KanTest.cancel_right w
  rw [e]
  exact KanTest.comp a h

end Inverses
end
end WeakUnits.Theta.Positive.Rect.Algebra
