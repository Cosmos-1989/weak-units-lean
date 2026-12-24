module
public import WeakUnits.BranchBridge

@[expose] public section

/-! # The unary portions of a route before its first and after its last branch -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

namespace Paths
variable {G : U.Ends → Type}
    {x y z t a b c u v : Tile G} {D : Widths U}
    {i j k p q r s : Nat} {l m n h : List (Sigma G)}

variable (D : Widths U)

theorem depth_append (l m : List (Sigma G)) : depth D (l ++ m) = depth D l + depth D m :=
  append _ _ _

theorem depth_reverse (l : List (Sigma G)) : depth D l.reverse = depth D l := by
  simp only [depth,tally,List.map_reverse,List.sum_reverse]

def lead : List (Sigma G) → Nat
  | [] => 0
  | a :: t => if (branches D G).onGen a.2 = 0 then lead t + 1 else 0

theorem lead_append (l m : List (Sigma G)) :
    lead D (l ++ m) = lead D l + if depth D l = 0 then lead D m else 0 := by
  induction l with
  | nil => simp [lead,depth,tally]
  | cons a t ih =>
    have e : depth D (a :: t) = (branches D G).onGen a.2 + depth D t :=
      depth_append D [a] t
    rw [List.cons_append,lead,lead,ih,e]
    repeat' split
    all_goals omega

theorem lead_all (h : depth D l = 0) : lead D l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : depth D (a :: l) = (branches D G).onGen a.2 + depth D l :=
      depth_append D [a] l
    rw [lead,ite_eq_left (by omega),ih (by omega),List.length_cons]

/-- The exterior statistic only charges one selected input path and
    one selected output path. It is used on routes of positive depth. -/
def cost (l : List (Sigma G)) := lead D l + lead D l.reverse

theorem cost_prefix (h : depth D l = 0) (e : 0 < depth D m) :
    cost D (l ++ m) = l.length + cost D m := by
  have q : depth D m.reverse ≠ 0 := by rw [depth_reverse]; omega
  rw [cost,lead_append,ite_eq_left h,lead_all D h,List.reverse_append,lead_append,
    ite_eq_right q,cost]
  omega

theorem cost_suffix (h : depth D m = 0) (e : 0 < depth D l) :
    cost D (l ++ m) = cost D l + m.length := by
  have q : depth D m.reverse = 0 := (depth_reverse D _).trans h
  rw [cost,lead_append,ite_eq_right (Nat.ne_of_gt e),List.reverse_append,lead_append,
    ite_eq_left q,lead_all D q,List.length_reverse,cost]
  omega

end Paths

end
end WeakUnits.Cells.Plane
