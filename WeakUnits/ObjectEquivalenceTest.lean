module
public import WeakUnits.TransportInverseWitnesses

@[expose] public section

/-! # In complete families object equivalence is exactly connectedness of labels -/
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

open Algebra.Rows (alternating_left alternating_right)
open Pasting.Families (atCoord)
variable {a b : (objects M).obj 0}

theorem total_unit {u : Arrow 1 3} {z : Points (objects M) 3 0}
    {e : z ∘ atV u = repeated a} {t : ((rows M).space z).obj 0}
    (h : (rows M).CompositeUnit u z a e t) :
    (identityAt M.space).saturation.has ((readAt M u).app t.val) := by
  obtain ⟨v,l⟩ := image_zero.mp h
  have g := Pasting.Arc.from_fibre l
  unfold Algebra.Rows.sideAt at g
  rw [named_val] at g
  exact image_zero.mpr ⟨v.val,g.components⟩

theorem same_ends (t : (axis M.space 1).obj 0) (h : (identityAt M.space).saturation.has t) :
    (objects M).cls ((labels M 1).app t 0) = (objects M).cls ((labels M 1).app t 1) := by
  obtain ⟨v,g⟩ := image_zero.mp h
  have u := congrArg (labels M 1).components g
  change (Power (objects M) 1).cls ((labels M 1).app ((readAt M (Arrow.drop 1)).app v)) =
    (Power (objects M) 1).cls ((labels M 1).app t) at u
  have q : (labels M 1).app ((readAt M (Arrow.drop 1)).app v) =
      (select _ (Arrow.drop 1)).app ((labels M 0).app v) :=
    congrArg (fun g => Map.app g v) (read_over M (Arrow.drop 1))
  rw [q] at u
  have d (i : Fin 2) := congrArg (atCoord (fun _ : Fin 2 => objects M) i).components u
  exact (d 0).symm.trans (d 1)

theorem path_of_related (s : AxisComplete M.space) (d : (rows M).Related a b) :
    (objects M).cls a = (objects M).cls b := by
  obtain ⟨t,l,r⟩ := d
  let u : Arrow 1 3 := Strings.endpoints 1 2 (by decide) (by decide)
  have k := same_ends (M := M) ((readAt M u).app t.val)
    (s.contains t.val (total_unit l) (total_unit r))
  have e : (labels M 1).app ((readAt M u).app t.val) = (select _ u).app (alternating a b) :=
    (congrArg (fun g => Map.app g t.val) (read_over M u)).trans
      (congrArg (select _ u).app (Eq.trans t.property ((Power _ 3).constant_zero _)))
  rw [e] at k
  change (objects M).cls (alternating a b (atV u 0)) =
    (objects M).cls (alternating a b (atV u 1)) at k
  have u₀ : atV u 0 = 1 := rfl
  have u₁ : atV u 1 = 2 := rfl
  rw [u₀,u₁] at k
  exact k

theorem related_iff (s : Based M) (c : AxisComplete M.space) (a b : (objects M).obj 0) :
    (rows M).Related a b ↔ (objects M).cls a = (objects M).cls b :=
  ⟨path_of_related c,related_of_path s⟩

end Bundle
end
end WeakUnits.Theta.Positive.Rect.Algebra
