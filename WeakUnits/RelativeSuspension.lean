module
public import WeakUnits.IntervalLimit

@[expose] public section

/-! # The relative suspension diagram and its endpoint object -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Boundary
noncomputable section
open Pasting (Over)
variable {P : Space W.step} {Z : Simp} (A : Boundary P Z) {S R : Shape C}

def suspIndex (W : Wide C) : Index W W.step := ⟨suspension C,fun k => up_mem k⟩

def SpaceEdge (P : Space W.step) : Space W := P.pull (suspIndex W)

def tip (P : Space W.step) := P.obj (pt C)

structure Pair (n : Nat) where
  key : Z.obj n
  left : (tip P).obj n
  right : (tip P).obj n
  atLeft : (A.proj (pt C)).app left = key
  atRight : (A.proj (pt C)).app right = key

theorem Pair.ext {A : Boundary P Z} {a b : A.Pair n} (h : a.left = b.left)
    (g : a.right = b.right) : a = b := by
  have t := a.atLeft.symm.trans ((congrArg (A.proj _).app h).trans b.atLeft)
  cases a
  cases b
  cases t
  cases h
  cases g
  rfl

def ends : Simp where
  obj := A.Pair
  act u a := ⟨Z.act u a.key,(tip P).act u a.left,(tip P).act u a.right,
    ((A.proj _).natural u _).trans (congrArg (Z.act u) a.atLeft),
    ((A.proj _).natural u _).trans (congrArg (Z.act u) a.atRight)⟩
  ident t := Pair.ext ((tip P).ident t.left) ((tip P).ident t.right)
  comp u v t := Pair.ext ((tip P).comp u v t.left) ((tip P).comp u v t.right)

def endpoint (x : C.Obj) : Map (P.obj (susp x)) A.ends where
  app t := ⟨(A.proj _).app t,(P.act (Strings.source x) (vertex_mem W _ _)).app t,
    (P.act (target x) (vertex_mem W _ _)).app t,A.fixed _ _ _,A.fixed _ _ _⟩
  natural u t := Pair.ext ((P.act _ _).natural u t) ((P.act _ _).natural u t)

theorem action {f g : (wreath C).hom S R} {p : W.step.has f} {q : W.step.has g}
    (e : f = g) (t : (P.obj R).obj n) : (P.act f p).app t = (P.act g q).app t := by
  subst g
  rfl

def suspended : Boundary (SpaceEdge P) A.ends where
  proj x := A.endpoint x
  fixed := by
    intro x y n f k t
    apply Pair.ext
    · exact (P.comp (Strings.source x) (up f) (vertex_mem W _ _) (up_mem k) t).trans
        (by apply action; apply point_one; rfl)
    exact (P.comp (target x) (up f) (vertex_mem W _ _) (up_mem k) t).trans (by apply action; apply point_one; rfl)

def origin : Map A.ends Z := ⟨fun a => a.key,fun _ _ => rfl⟩

end
end Boundary
end Positive
end WeakUnits.Theta
