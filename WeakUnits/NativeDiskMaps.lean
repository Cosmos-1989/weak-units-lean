module
public import WeakUnits.NativeDisks

@[expose] public section

/-! # Naturality of the four iterated globe inclusions -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

namespace FourNerve
variable {U V L : Four.{0}} (u : StrictMap U V) (v : StrictMap V L)

open Native.String (bead point)
open Disks (globes)

theorem disk₁ {a} (t : U.one.X a) :
    ((onNerve u).val ((globes 4).upper (0 : Fin 4))).app (m := 0) (j₁ U t) =
      j₁ V (u.one.val a t) := by
  unfold j₁
  refine (String.bead_map (onFirst u) _).trans ?_

  exact congrArg (fun z => bead (N := first V) (x := (theta 3).pt) z)
    (String.point_map (onSecond u) t)

theorem disk₂ {a} (t : U.two.X a) :
    ((onNerve u).val ((globes 4).upper (1 : Fin 4))).app (m := 0) (j₂ U t) =
      j₂ V (u.two.val a t) := by
  unfold j₂
  refine (String.bead_map (onFirst u) _).trans ?_
  refine congrArg (fun z => bead (N := first V) (x := susp ((theta 2).pt)) z) ?_
  refine (String.bead_map (onSecond u) _).trans ?_
  exact congrArg (fun z => bead (N := second V) (x := (theta 2).pt) z)
    (String.point_map (onThird u) t)

theorem disk₃ {a} (t : U.three.X a) :
    ((onNerve u).val ((globes 4).upper (2 : Fin 4))).app (m := 0) (j₃ U t) =
      j₃ V (u.three.val a t) := by
  unfold j₃
  refine (String.bead_map (onFirst u) _).trans ?_
  refine congrArg (fun z => bead (N := first V) (x := susp (susp ((theta 1).pt))) z) ?_
  refine (String.bead_map (onSecond u) _).trans ?_
  refine congrArg (fun z => bead (N := second V) (x := susp ((theta 1).pt)) z) ?_
  refine (String.bead_map (onThird u) _).trans ?_
  exact congrArg (fun z => bead (N := third V) (x := (theta 1).pt) z)
    (String.point_map (onLast u) t)

theorem disk₄ {a} (t : U.four.X a) :
    ((onNerve u).val ((globes 4).upper (3 : Fin 4))).app (m := 0) (j₄ U t) =
      j₄ V (u.four.val a t) := by
  unfold j₄
  refine (String.bead_map (onFirst u) _).trans ?_
  refine congrArg (fun z => bead (N := first V) (x := susp (susp (susp ((theta 0).pt)))) z) ?_
  refine (String.bead_map (onSecond u) _).trans ?_
  refine congrArg (fun z => bead (N := second V) (x := susp (susp ((theta 0).pt))) z) ?_
  refine (String.bead_map (onThird u) _).trans ?_
  refine congrArg (fun z => bead (N := third V) (x := susp ((theta 0).pt)) z) ?_
  refine (String.bead_map (onLast u) _).trans ?_
  rfl

end FourNerve
end Native
end
end WeakUnits.Cells
