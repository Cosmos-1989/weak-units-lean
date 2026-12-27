module
public import WeakUnits.JointStep

@[expose] public section

/-! # The composition triangles of an arbitrary positive nerve label -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive Family
namespace Native

open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
namespace Labels
variable {A : Layer S} {N : System A.next (site n)}

    {h : d < directions} {I : Type} (l : I → B) {x y : (theta n).Obj} {k r : Nat}

namespace Joint
open Family.Mark (Tags Points bounds jointTarget UnitPath)
open Theta.Positive.Assembly (prod sum fullProd fullSum productMap productMarks)
open Theta.Positive.Row (horizontal along slice)
open Theta.Positive.Rect (block)
open Pasting (Simp Arrow HEquiv)
open Outer (arr dom cod one)
open Unital.Change (chosen obj forget atV)
variable {T : B → Pre (theta (n+1))}
    (p : ∀ a, Mor ((extend h N).space a) (restrict (site (n+1)) (T a)))
    {R H : Shape (theta n)} {U : FamilyOf (n := n+1) (extend h N)}

open Family.Mark (positive_leg)
variable {x y z : A.X a}

def edge (v : Cells.Hom (atoms N) x y) :=
  cell (bd x y) (p a) (R := (theta n).pt) v 0

theorem leg_value {q : Side} {u v : A.X a}
    (r : String N a (rep (theta n).pt 2)) (t : Cells.Hom (atoms N) u v)
    (w : r.along h (leg (theta n).pt q) (positive_leg _ _ _) =
      String.bead (N := N) (x := (theta n).pt) t) :
    ((T a).act (leg (theta n).pt q)).app
      (((p a).val _).app (m := 0) r) = (edge p t).val :=
  ((p a).natural (n := 0) (leg (theta n).pt q)
    (positive_leg (site n) _ _) r).symm.trans
      (congrArg (((p a).val _).app (m := 0)) w)

theorem triangle (s : Cells.Hom (atoms N) x y) (t : Cells.Hom (atoms N) y z) :
    Outer.Tri (C := theta n) (T a) (edge p s).val (edge p t).val
      (edge p (Cells.times (atoms N) ⟨d,h⟩ rfl s t)).val := by
  let r := String.bin (N := N) (x := (theta n).pt) s t
  exact ⟨((p a).val _).app (m := 0) r,
    leg_value p r s (String.fst s t h),leg_value p r t (String.snd s t h),
    leg_value p r _ (String.outside s t h)⟩

end Joint

end Labels
end Native
end
end WeakUnits.Cells
