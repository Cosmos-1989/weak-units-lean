module
public import WeakUnits.SimplexLiftDeformation

@[expose] public section

/-! # Recovering any simplicial map from its diagram of lifted simplices -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

variable (p : Map E S)

theorem evaluation_section : (constantSection p).thenMap (eval p) = identity E :=
  Map.ext fun x => E.ident x

def middle : Map (diag (lifts p)) (diag (lifts p)) where
  app x := deform false x (Cylinder.const 0 _)
  natural f x := deform_natural false f x (Cylinder.const 0 _)

def first_motion : Homotopy (middle p) ((eval p).thenMap (constantSection p)) where
  run := deform false
  natural := deform_natural false
  start _ := rfl
  finish {n} x := by
    apply Pair.ext
    · exact congrArg (fun f : Map (diag (lifts p)) S => f.app x) (eval_over p).symm
    apply Map.ext
    intro m y
    exact (congrArg (fun v => x.right.app (y.1,v)) (finish_bend y.2 y.1)).trans
      (x.right.natural y.1 (Arrow.ident _,Arrow.ident _))

def second_motion : Homotopy (middle p) (identity (diag (lifts p))) where
  run := deform true
  natural := deform_natural true
  start x := Pair.ext rfl (Map.ext fun y =>
    congrArg (fun v => x.right.app (y.1,v)) (begin_same y.1 y.2))
  finish x := Pair.ext rfl (Map.ext fun y =>
    congrArg (fun v => x.right.app (y.1,v)) (finish_bend y.1 y.2))

theorem evaluation_equiv : HEquiv (eval p) :=
  ⟨constantSection p,.trans (.symm (.step (first_motion p))) (.step (second_motion p)),
    .of_eq (evaluation_section p)⟩

theorem fixed_diagonal (b : Bool) (x : (diag (lifts p)).obj n) (t : Arrow n 1) :
    (eval p).app (deform b x t) = (eval p).app x := by
  have d : trace b (Arrow.ident n) (Arrow.ident n) t = Arrow.ident n := by
    cases b <;> exact bend_fixed _ _
  exact congrArg (fun v => x.right.app (Arrow.ident n,v)) d

end Total
end
end WeakUnits.Theta.Bisimplex
