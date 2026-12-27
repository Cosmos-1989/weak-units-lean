module
public import WeakUnits.NativeZero
public import WeakUnits.NativeBinary
public import WeakUnits.NativeSlice
public import WeakUnits.ClassRecognition

@[expose] public section

/-! # Recognition of components of the realized spaces of arrows -/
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
    {h : d < directions} {A' : Layer T} {N' : System A'.next (site n)}
    {p : Step f A A'} {m : Map p.next N N'} {x y : A.X a}
open Outer.DK (sends onHom onHomAt)

variable {D : FamilyOf (n := n+1) (extend h N)} {D' : FamilyOf (n := n+1) (extend h N')}
    (e : Preserves (n := n+1) (String.extendMap m h) D D')

open Outer.Action (vertex_src vertex_dst rel_iff)
open Outer (arr ob dom cod Same)
open Family.Mark (positive_leg)
variable {z : A.X a}

def entry {N : System S (site n)} (F : FamilyOf N) {a} (t : (N.atShape (theta n).pt).X a) :=
  ((insert (F a)).val (theta n).pt).app (m := 0) t

def ClassOf {N : System S (site n)} (F : FamilyOf N) : Parallel (N.atShape (theta n).pt) :=
  fun a s t => ((realize (F a)).obj (theta n).pt).cls (entry F s) =
    ((realize (F a)).obj (theta n).pt).cls (entry F t)

theorem covers_point {N : System S (site n)} (F : FamilyOf N) (a : B)
    (w : ((realize (F a)).obj (theta n).pt).obj 0) :
    ∃ t : (N.atShape (theta n).pt).X a,
      ((realize (F a)).obj (theta n).pt).cls (entry F t) =
      ((realize (F a)).obj (theta n).pt).cls w := by
  cases n with
  | zero => exact (ground_equivalence F a _).onto w
  | succ m => exact ObjectPart.essential (F a) w

abbrev atoms (N : System A.next (site n)) := N.atShape (theta n).pt

variable (D) {b : A.Ends}
def vertex (t : (atoms N).X b) := cell b (insert (D b.wall)) (R := (theta n).pt) t 0

theorem computes (t : (atoms N).X b) :
    ((inclusion D b).val (theta n).pt).app (entry (down D) t) = vertex D t :=
  congrArg (fun q : Mor (N.space b) (restrict (site n) (realizedRoom D b)) => (Mor.val q (theta n).pt).app (m := 0) t) (inclusion_agrees D b)

theorem equivalent (c : Correct D) (s t : (atoms N).X b) :
    ClassOf (down D) b s t ↔ Same (C := theta n) (W := site n) (X := realize (D b.wall))
      (Boundary.closed (site (n+1)) _) (vertex D s).val (vertex D t).val := by
  refine Iff.trans ?_ (rel_iff (u := vertex D s) (v := vertex D t)
    (Boundary.Good.endpoints (S := Support.thetaSystem n)
      (Boundary.good (Realization.complete (D b.wall)).fibrant (site (n+1))) (theta n).pt)).symm
  change ClassOf (down D) b s t ↔ ((realizedRoom D b).obj (theta n).pt).cls (vertex D s) =
    ((realizedRoom D b).obj (theta n).pt).cls (vertex D t)
  rw [← computes D s, ← computes D t]
  exact ⟨fun w => congrArg ((inclusion D b).val (theta n).pt).components w,
    (c b _).one⟩

end Labels
end Native
end
end WeakUnits.Cells
