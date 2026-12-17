module
public import WeakUnits.IntervalReflection
public import WeakUnits.RelativeLimitLifts

@[expose] public section

/-! # The comparison from a positive presheaf to its homotopy right extension at a shape -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P : Space W} {Z : Simp}

structure Boundary (P : Space W) (Z : Simp) where
  proj : ∀ x, Map (P.obj x) Z
  fixed : ∀ {x y n} (f : C.hom x y) (g : W.has f) (t : (P.obj y).obj n),
    (proj x).app ((P.act f g).app t) = (proj y).app t

namespace Boundary
variable (A : Boundary P Z)

def level (x : C.Obj) : Pasting.Over Z := ⟨P.obj x,A.proj x⟩

def over (F : Index V W) (x : C.Obj) : (Slice.diagram F x (P.pull F)).Base Z :=
  ⟨fun a => A.proj (F.obj a.src),fun g t => A.fixed _ (F.keep g.mem) t⟩

def source (t : (P.obj x).obj n) (a : Slice F x) (u : Arrow m n) :=
  (P.act a.arrow a.pos).app ((P.obj x).act u t)

theorem compat (t : (P.obj x).obj n) (u : Arrow m n) {a b : Slice F x} (g : Slice.To a b) :
    (P.act (F.map g.leg) (F.keep g.mem)).app (source t b u) = source t a u := by
  refine (P.comp _ _ _ _ _).trans ?_
  have e (f : C.hom (F.obj a.src) x) (h : W.has f) (r : f = a.arrow) :
      (P.act f h).app ((P.obj x).act u t) = source t a u := by subst f; rfl
  exact e _ _ g.comm

def cone (F : Index V W) (t : (P.obj x).obj n) :
    Bar.Cone (Slice.diagram F x (P.pull F)) (simplex n) where
  val p u := source t p.first u
  natural v p u := ((P.act p.first.arrow p.first.pos).natural v _).symm.trans
    ((congrArg (P.act p.first.arrow p.first.pos).app ((P.obj x).comp v u t)).trans
      (compat t _ (p.front v)).symm)

def eta (F : Index V W) (x : C.Obj) : Pasting.Over.Hom (A.level x) (A.over F x).limit where
  map :=
    { app := fun t => ⟨(A.proj x).app t,cone F t,fun p u =>
        (A.fixed p.first.arrow p.first.pos _).trans ((A.proj x).natural u t)⟩
      natural := fun v t => Bar.Diagram.Base.Section.ext ((A.proj x).natural v t)
        (Bar.Cone.ext fun p u => congrArg (P.act p.first.arrow p.first.pos).app
          ((P.obj x).comp u v t)) }
  base _ := rfl

def Dense (F : Index V W) (x : C.Obj) := Pasting.Over.Equiv (A.eta F x)

end Boundary
end Positive
end WeakUnits.Theta
