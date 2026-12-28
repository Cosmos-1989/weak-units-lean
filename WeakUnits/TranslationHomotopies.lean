module
public import WeakUnits.EvaluateAlong
public import WeakUnits.FunctorialClasses

@[expose] public section

/-! # The actual translation maps are homotopic to the table evaluations -/

namespace WeakUnits.Cells.Native.Tower.Tensor
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Realization (send Pointwise)
open Labels.Arrays (Closed table strict_value)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w}

open Pasting.Translation (Test)
open Labels.Arrays (WeakAt)
variable {x : A.X a} {p : U.layer.X (bd x x)}

open Pasting (HEquiv)
open Pasting.Translation (evaluate test_iff flip)
open Pasting.Coordinates (joint)

open Pasting (Homotopic)
open Labels (entry ClassOf)
open Labels.Arrays (left_value right_value)
variable {y : A.X a} (r : U.Recursive) (D : Binary h U a)

theorem evaluation_transform {X Y P Q : Pre (theta n)}
    {f : Transform X Y} {p : Transform Y P} {q z : Transform Y Q}
    {p' : Transform X P} {q' z' : Transform X Q} (l : f.thenMap p = p')
    (m : f.thenMap q = q') (o : f.thenMap z = z') (t : (theta n).Obj)
    (e : HEquiv (joint (p.val t) (q.val t))) (g : HEquiv (joint (p'.val t) (q'.val t)))
    (u : (P.obj t).obj 0) :
    Homotopic ((evaluate g u).thenMap (z'.val t)) ((evaluate e u).thenMap (z.val t)) :=
  Pasting.Translation.evaluate_along (f := f.val t) e g
    (congrArg (fun b => Transform.val b t) l) (congrArg (fun b => Transform.val b t) m)
    (congrArg (fun b => Transform.val b t) o) u

theorem lambda_comparison (c : Closed h U.marks a) (p : U.layer.X (bd x x))
    (y : A.X a) (t : (theta n).Obj) :
    Homotopic (lambda D p y t)
      ((table h c).left r.products (x := x) (entry U.marks (name U p)) y t) :=
  evaluation_transform (triangle_fst r c x x y) (triangle_snd r c x x y)
    (triangle_out r c x x y) t ((table h c).binary r.products x x y t) (D.comparison x x y t)
    (visit p t)

theorem rho_comparison (c : Closed h U.marks a) (p : U.layer.X (bd x x))
    (y : A.X a) (t : (theta n).Obj) :
    Homotopic (rho D p y t)
      ((table h c).right r.products (x := x) (entry U.marks (name U p)) y t) :=
  evaluation_transform (triangle_snd r c y x x) (triangle_fst r c y x x)
    (triangle_out r c y x x) t (flip ((table h c).binary r.products y x x t))
    (flip (D.comparison y x x t)) (visit p t)

end
end WeakUnits.Cells.Native.Tower.Tensor
