module
public import WeakUnits.NativeTransport
public import WeakUnits.LevelDisplay
public import WeakUnits.HomDisplay

@[expose] public section

/-! # The selected grid isomorphism commutes with points, suspensions and the inherited markings -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

open Theta.Positive Family
namespace Native

namespace Image
variable {F : Family S (n+1)} {A : Layer S}
    {N : System A.next (site n)} {M : Mark F A} {G : Grids M.inside} (u : Image N G)
    {x y : (theta n).Obj} {X Y : Shape (theta n)} {l m k : Nat}

open Labels (FamilyOf down Correct inner point)
open Assembly (Realized succeeds)
open Realization (realize insert Pointwise)
open Disks (globes)
open Outer.DK (sends onHomAt specified)
variable {h : d < 4} {D : FamilyOf (n := n+1) (extend h N)}
    {E : ∀ a, Marking (globes (n+1)) ((M.select G h).diagrams a)}
    {T : B → Pre (theta (n+1))} {Y : A.Ends → Pre (theta n)}
    {p : ∀ a, Mor ((M.select G h).diagrams a) (restrict (site (n+1)) (T a))}
    {q : ∀ b, Mor (G.diagrams b) (restrict (site n) (Y b))}
    {e : A.Ends}

theorem pin (h : d < 4) (z : A.X a) :
    (((u.step (M := M) h).map a).val (pt (theta n))).app (m := 0) (String.point N z) =
      M.nodeGrid G h z :=
  Subtype.ext (u.point (M := M) z)

theorem lift_bead (h : d < 4) (t : (N.atShape x).X e) (r : Nat) :
    (((u.step (M := M) h).map e.wall).val (susp x)).app (m := r)
      (String.bead (N := N) (x := x) t) =
      M.suspendGrid G h e (((u.map e).val x).app (m := r) t) :=
  Subtype.ext (u.bead (M := M) t)

theorem inherit_marks (s : (u.step (M := M) h).Respects D E) :
    u.Respects (down (n := n) D) (M.nextMarks G h E) := by
  intro b i t
  apply (s b.wall i.succ (String.bead (N := N) (x := (globes n).upper i) (b := b) t)).trans
  exact iff_of_eq (congrArg ((E b.wall).has _) (u.lift_bead (M := M) h t 0))

def along
    (a : B) (f : Transform (realize (D a)) (T a)) :=
  (insert (D a)).seq (arrow (site (n+1)) f) = ((u.step (M := M) h).map a).seq (p a)

theorem sends_pin {f : Transform (realize (D a)) (T a)}
    (l : u.along (p := p) a f) (z : A.X a) :
    sends (C := theta n) f (Labels.atObj D z) = M.pointAt G h p z :=
  (congrArg (fun q => (Mor.val q (pt (theta n))).app (m := 0) (String.point N z)) l).trans
    (congrArg ((p a).val _).app (u.pin (M := M) h z))

end Image
end Native
end
end WeakUnits.Cells
