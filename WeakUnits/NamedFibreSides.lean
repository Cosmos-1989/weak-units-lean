module
public import WeakUnits.ReflectFibreWitnesses
public import WeakUnits.ProductComponents

@[expose] public section

/-! # Reading the long sides of an inverse witness in a family of strings -/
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

namespace Bundle
open Algebra.Rows (singleObject repeated alternating left right)
open Inverses (triple)
open Prolong.Full (axis identityAt AxisComplete)
open Pasting.Arc (atEnd Joins Rel)
open Pasting.ComponentsOf (image_zero)

abbrev labels (M : Bundle C) (m : Nat) : Map (axis M.space m) (Power (objects M) m) :=
  M.proj.val (m,C.pt)

abbrev readAt (M : Bundle C) (u : Arrow m n) : Map (axis M.space n) (axis M.space m) :=
  M.space.act (u,C.unit C.pt)

theorem read_over (M : Bundle C) (u : Arrow m n) :
    (readAt M u).thenMap (labels M m) = (labels M n).thenMap (select _ u) :=
  Map.ext (M.proj.natural (x := (m,C.pt)) (y := (n,C.pt)) (u,C.unit C.pt))

theorem named_val (u : Arrow m n) (z : Points (objects M) n 0) (v : Points (objects M) m 0)
    (e : z ∘ atV u = v) (t : ((rows M).space z).obj k) :
    (((((rows M).named u z v e).val C.pt).app t).val) = (readAt M u).app t.val := by
  cases e
  rfl

def point (s : Based M) : Map (objects M) (axis M.space 0) :=
  (single _).inv.thenMap (Classical.choice (TrivialFibration.contracts (based_trivial s C.pt))).sectionMap

theorem label_point (s : Based M) (a : (objects M).obj m) :
    (labels M 0).app ((point s).app a) = singleObject a :=
  (Classical.choice (TrivialFibration.contracts (based_trivial s C.pt))).right _

def objPoint (s : Based M) (a : (objects M).obj 0) :
    ((rows M).space (singleObject a)).obj 0 :=
  ⟨(point s).app a,(label_point s a).trans ((Power _ 0).constant_zero _).symm⟩

theorem named_unit (s : Based M) {u : Arrow 1 3} {z : Points (objects M) 3 0}
    (a : (objects M).obj 0) (e : z ∘ atV u = repeated a)
    (t : ((rows M).space z).obj 0)
    (w : Rel (labels M 1) ((identityAt M.space).app ((point s).app a))
      ((readAt M u).app t.val)) :
    (rows M).CompositeUnit u z a e t := by
  apply image_zero.mpr
  refine ⟨objPoint s a,Pasting.Arc.to_fibre ?_⟩
  rw [Rows.sideAt,named_val]
  exact w

end Bundle
end
end WeakUnits.Theta.Positive.Rect.Algebra
