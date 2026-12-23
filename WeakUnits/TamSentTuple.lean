module
public import WeakUnits.TamReflectBase

@[expose] public section

/-! # Fibre maps with a prescribed name for the image tuple -/

namespace WeakUnits.Tamsamani.Coordinates
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Positive.Rect (delta)
open Theta.Positive.Rect renaming product → grid
open Pasting (Arrow Simp Map HEquiv SimpIso TrivialFibration KanObject)
noncomputable section
variable {m n k l r : Nat} {p q s : Shape n} {X Y Z : Space.{0} n}
    {U V : Pre (grid n)}

open Transfer
open Theta.Positive.Rect.Tuple renaming Points → Pts, fibre → EF, atVertex → nodeAt
open Theta.Positive.Rect.Prolong.Full.InnerIndex (lane laneMap move)
variable {A B : Space.{0} (n+1)} {S T : Pre (grid (n+1))}

open Recursive.Essential (Obj Cell Eqv Step Related pair face eqv_map)
open Theta.Positive.Rect.Tuple (walk connected)
open Theta.Positive.Rect.Multi (Fold TopHoms)

open Recursive.Essential (FibreDK Input Diagram detect_T comparison_span)
open Theta.Positive.Rect.Multi (truncated truncated_iff)
open Ordinary (RelFun)

open Recursive.Essential (pull label cl_eq represented reflected globular mul_restrict
  d02 d13 d012 d123 identity multiply hit_three isomorphic)
open Theta.Positive.Rect.Prolong.Full (AxisComplete identityAt side)
open Theta.Positive.Rect.Prolong.Full renaming axis → level
variable {x y : Obj A}

open Theta.Positive.Rect.Multi (Onto OnHoms recognize)
open Pasting (Truncated)
variable {c : Chart X U} {d : Chart Y V} {f : Hom X Y} {q : Transform U V}

open Theta.Positive.Rect.Tuple (induced send)
variable {c : Chart A S} {d : Chart B T} {f : Hom A B} {q : Transform S T}

def pushed (q : Transform S T) (z : Pts S m) (b : Pts T m) (h : b = send q z) :
    Transform (EF S z) (EF T b) :=
  h.symm ▸ induced q z

theorem pushed_val (q : Transform S T) (z : Pts S m) (b : Pts T m) (h : b = send q z)
    (t : (grid n).Obj) (x : ((EF S z).obj t).obj k) :
    (((pushed q z b h).val t).app x).val = (q.val (m,t)).app x.val := by
  subst b
  rfl

theorem pushed_iff (q : Transform S T) (z : Pts S m) (b : Pts T m) (h : b = send q z)
    (t : (grid n).Obj) :
    HEquiv ((pushed q z b h).val t) ↔ HEquiv ((induced q z).val t) := by
  subst b
  rfl

theorem Square.onCut (s : Square c d f q) (a : Tuple A m) :
    Square (c.cut a) (d.cut (fun i => f.app (a i))) (fibreNat f a)
      (pushed q (c.list a) (d.list (fun i => f.app (a i))) (funext fun i => s.atObj (a i))) :=
  fun x => Subtype.ext ((s x.val).trans (pushed_val _ _ _ _ _ ((c.cut a).map.app x)).symm)

theorem Square.onto (s : Square c d f q) (k : Fold (n+1) T) (e : FibreDK f) : Onto q := by
  intro y
  obtain ⟨b,rfl⟩ := d.obj_onto y
  obtain ⟨a,t⟩ := e.1 b
  exact ⟨c.obj a,(congrArg _ (s.atObj a).symm).trans ((d.object_iff k _ _).mp t)⟩

end
end WeakUnits.Tamsamani.Coordinates
