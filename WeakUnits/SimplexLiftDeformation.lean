module
public import WeakUnits.SimplexBend

@[expose] public section

/-! # Deforming the lift of a base simplex without moving its diagonal -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

variable {p : Map E S}

def constantSection (p : Map E S) : Map E (diag (lifts p)) where
  app x := ⟨p.app x,((name E).val _).app x,
    Map.ext fun y => (p.natural y.1 x).symm⟩
  natural f x := Pair.ext (p.natural f x) (Map.ext fun y => E.comp y.1 f x)

theorem on_coordinates (x : (diag (lifts p)).obj n) (u v : Arrow m n) :
    p.app (x.right.app (u,v)) = S.act u x.left :=
  congrArg (fun q : ((box S).obj n).obj n => q.app (u,v)) x.agree.symm

/-- Both deformations start at the pointwise minimum. Their ends are
the two projections. The base coordinate always stays fixed. -/
def trace (b : Bool) (u v : Arrow m n) (t : Arrow n 1) : Arrow m n :=
  match b with
  | false => bend v u t
  | true => bend u v t

theorem trace_post (b : Bool) (f : Arrow n l) (u v : Arrow m n) (t : Arrow l 1) :
    (trace b u v (f.comp t)).comp f = trace b (u.comp f) (v.comp f) t := by
  cases b
  · exact bend_post f v u t
  exact bend_post f u v t

theorem trace_pre (b : Bool) (f : Arrow l m) (u v : Arrow m n) (t : Arrow n 1) :
    trace b (f.comp u) (f.comp v) t = f.comp (trace b u v t) := by cases b <;> rfl

def deform (b : Bool) (x : (diag (lifts p)).obj n) (t : Arrow n 1) :
    (diag (lifts p)).obj n where
  left := x.left
  right :=
    { app := fun y => x.right.app (y.1,trace b y.1 y.2 t)
      natural := fun f y => (congrArg (fun v => x.right.app (f.comp y.1,v))
        (trace_pre b f y.1 y.2 t)).trans (x.right.natural f (y.1,trace b y.1 y.2 t)) }
  agree := Map.ext fun y => (on_coordinates x y.1 (trace b y.1 y.2 t)).symm

theorem deform_natural (b : Bool) (f : Arrow m n)
    (x : (diag (lifts p)).obj n) (t : Arrow n 1) :
    deform b ((diag (lifts p)).act f x) (f.comp t) =
      (diag (lifts p)).act f (deform b x t) :=
  Pair.ext rfl (Map.ext fun y => congrArg (fun v => x.right.app (y.1.comp f,v))
    (trace_post b f y.1 y.2 t))

end Total
end
end WeakUnits.Theta.Bisimplex
