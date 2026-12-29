module
public import WeakUnits.LiftObjectString

@[expose] public section

/-! # Paths of objects give inverse witnesses with the two homotopies in fixed fibres -/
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

open Pasting.Arc (constant natural)
open Algebra.Rows (alternating_left alternating_right)
variable {a b : (objects M).obj 0} {w : (objects M).obj 1}

theorem identity_track (s : Based M) (h : atEnd w 0 = a) (k : atEnd w 1 = b) :
    Joins (labels M 1) (repeated w)
      ((identityAt M.space).app ((point s).app a))
      ((identityAt M.space).app ((point s).app b)) := by
  let d := (point s).thenMap (identityAt M.space)
  refine ⟨d.app w,(natural d w 0).symm.trans (congrArg d.app h),
    (natural d w 1).symm.trans (congrArg d.app k),?_⟩
  exact (congrArg (fun g => Map.app g ((point s).app w)) (read_over M (Arrow.drop 1))).trans
    (congrArg (select (objects M) (Arrow.drop 1)).app (label_point s w))

theorem long_transport (s : Based M) (h : atEnd w 0 = a) (k : atEnd w 1 = b)
    (i j : Nat) (u : i ≤ j) (v : j ≤ 3) {z : (Power (objects M) 3).obj 1}
    (e : z ∘ atV (Strings.endpoints i j u v) = repeated w) {t : (axis M.space 3).obj 0}
    (q : Joins (labels M 3) z ((triple M.space).app ((point s).app a)) t) :
    Rel (labels M 1) ((identityAt M.space).app ((point s).app b))
      ((readAt M (Strings.endpoints i j u v)).app t) := by
  let r : Arrow 1 3 := Strings.endpoints i j u v
  have d := Joins.map (readAt M r) (select _ r) (read_over M r) q
  have g : (select (objects M) r).app z = repeated w := e
  rw [g] at d
  apply (Joins.transport (M.kan (1,C.pt)) (identity_track s h k) d).mp
  have l : (readAt M r).app ((triple M.space).app ((point s).app a)) =
      (identityAt M.space).app ((point s).app a) :=
    Inverses.triple_side (X := M.space) _ i j u v
  rw [l]
  exact .refl _

theorem related_of_path (s : Based M) (d : (objects M).cls a = (objects M).cls b) :
    (rows M).Related a b := by
  obtain ⟨w,h,k⟩ := Pasting.Families.lift_eq M.parameter.kan d
  obtain ⟨t,q⟩ := lift_alternating s h k
  let c := (objects M).constant a 1
  exact ⟨t,named_unit s b (alternating_left a b) t
    (long_transport s h k 0 2 _ _ (alternating_left c w) q),
    named_unit s a (alternating_right a b) t
      (long_transport s (constant a 0) (constant a 1) 1 3 _ _ (alternating_right c w) q)⟩

end Bundle
end
end WeakUnits.Theta.Positive.Rect.Algebra
