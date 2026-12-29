module
public import WeakUnits.NamedFibreSides

@[expose] public section

/-! # Moving the two repeated vertices of a string along an object path -/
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

open Pasting.Arc (constant natural lift)
open Algebra.Rows (alternating_left alternating_right alternating_map)
variable {a b : (objects M).obj 0} {w : (objects M).obj 1}

theorem constant_alternating {I : Type} (c : I) : alternating c c = (fun _ => c) := by
  funext i
  simp [alternating]

theorem at_alternating (u v : (objects M).obj 1) (i : Fin 2) :
    atEnd (X := Power (objects M) 3) (alternating u v) i =
      alternating (atEnd u i) (atEnd v i) :=
  alternating_map (fun e => atEnd e i) u v

theorem label_triple (s : Based M) (a : (objects M).obj 0) :
    (labels M 3).app ((triple M.space).app ((point s).app a)) = alternating a a := by
  have v := congrArg (fun g => Map.app g ((point s).app a)) (read_over M (Arrow.drop 3))
  change (labels M 3).app ((triple M.space).app ((point s).app a)) =
    (select _ (Arrow.drop 3)).app ((labels M 0).app ((point s).app a)) at v
  rw [v,label_point,constant_alternating]
  rfl

theorem lift_alternating (s : Based M) (h : atEnd w 0 = a) (k : atEnd w 1 = b) :
    ∃ t : ((rows M).space (alternating a b)).obj 0,
      Joins (labels M 3) (alternating ((objects M).constant a 1) w)
        ((triple M.space).app ((point s).app a)) t.val := by
  let v : (Power (objects M) 3).obj 1 := alternating ((objects M).constant a 1) w
  have u : atEnd v 0 = alternating a a := (at_alternating (M := M) ((objects M).constant a 1) w 0).trans
    (by rw [constant,h])
  have l : atEnd v 1 = alternating a b := (at_alternating (M := M) ((objects M).constant a 1) w 1).trans
    (by rw [constant,k])
  obtain ⟨r,d,e⟩ := Pasting.Arc.lift (M.kan (3,C.pt)) v 0 _ ((label_triple s a).trans u.symm)
  exact ⟨⟨atEnd r 1,(natural (labels M 3) r 1).trans
    ((congrArg (fun q => atEnd q 1) e).trans (l.trans ((Power _ 3).constant_zero _).symm))⟩,
    r,d,rfl,e⟩

end Bundle
end
end WeakUnits.Theta.Positive.Rect.Algebra
