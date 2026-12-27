module
public import WeakUnits.LabelledBinaryFaces
public import WeakUnits.NativeRowMarks

@[expose] public section

/-! # Outer composition carries pairs of fixed-boundary units to units -/
namespace WeakUnits.Cells.Native.Recognition
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf atoms down entry ClassOf Correct point cell inner room)
open Outer (CompleteSegal ob)
open Disks (globes pair)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {a : B}

variable {N : System A.next (site n)} {T : B → Pre (theta (n+1))}
    (p : ∀ a, Mor ((extend h N).space a) (restrict (site (n+1)) (T a)))
    {x y z : A.X a}
open Labels.Joint (individual edge)

open Twin (panel bothCols)
open Family.Mark (positive_leg)
variable {R Q : (theta n).Obj}
    (s : (N.atShape R).X (bd x y)) (t : (N.atShape R).X (bd y z))

theorem binary_left :
    ((T a).act (leg R .fst)).app (binary p s t) = (cell (bd x y) (p a) s 0).val :=
  (binary_leg p s t .fst).trans
    (congrArg (((p a).val _).app (m := 0)) (String.fst s t h))

theorem binary_right :
    ((T a).act (leg R .snd)).app (binary p s t) = (cell (bd y z) (p a) t 0).val :=
  (binary_leg p s t .snd).trans
    (congrArg (((p a).val _).app (m := 0)) (String.snd s t h))

theorem binary_out :
    ((T a).act (leg R .out)).app (binary p s t) =
      (cell (bd x z) (p a) ((N.atShape R).op (high h x y z) s t) 0).val :=
  (binary_leg p s t .out).trans
    (congrArg (((p a).val _).app (m := 0)) (String.outside s t h))

variable {D : Disks.Pair n}
    {u : (N.atShape D.high).X (bd x y)} {v : (N.atShape D.high).X (bd y z)}

theorem fixed_product (k : CompleteSegal (T a)) (l : Fixed D (individual p (bd x y)) u)
    (r : Fixed D (individual p (bd y z)) v) :
    Fixed D (individual p (bd x z)) ((N.atShape D.high).op (high h x y z) u v) := by
  obtain ⟨s,su,m⟩ := l
  obtain ⟨t,tv,g⟩ := r
  refine ⟨(N.atShape D.low).op (high h x y z) s t,?_,Twin.in_hom.mpr ?_⟩
  · intro j
    exact ((N.pull _ (inert_mem n _ (D.faces.embedded j))).mult (high h x y z) u v).trans
      (both ((N.atShape D.low).op (high h x y z)) (su j) (tv j))
  have b (j) : ((T a).act (bothCols (D.faces.face j))).app (binary p u v) = binary p s t :=
    (binary_faces p u v _ (inert_mem n _ (D.faces.embedded j))).trans
      (both (fun s t => binary p (R := D.low) (x := x) (y := y) (z := z) s t) (su j) (tv j))
  refine Twin.Motion.congr
    (Twin.composite b ?_ (Boundary.good k.fibrant (site (n+1))) D.faces.embedded D.split)
    (binary_out p s t) (binary_out p u v)
  intro j
  have e : j = 0 ∨ j = 1 := by omega
  rcases e with rfl|rfl
  · exact Twin.Motion.congr (Twin.in_hom.mp m) (binary_left p s t).symm (binary_left p u v).symm
  exact Twin.Motion.congr (Twin.in_hom.mp g) (binary_right p s t).symm (binary_right p u v).symm

end
end WeakUnits.Cells.Native.Recognition
