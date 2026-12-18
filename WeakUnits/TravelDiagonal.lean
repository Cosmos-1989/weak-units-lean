module
public import WeakUnits.MarkedRows

@[expose] public section

/-! # The diagonal diagram and the fibration to the moving spatial vertices -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Mosaic
open Pasting.Horn (misses)
variable {i j r s l : Nat} {J : Nat → Prop} {T : Pre (wreath C)} {B₀ : Support C}

variable {d a b : Nat}

namespace Flow
open Bisimplex (delta)
variable {G H J : SetPre (wreath C)} {X Y Z : Pre delta}

open Bisimplex (row rowMap)
variable {U V : Pasting.Sub (simplex m)} {a : NatMap G H}

namespace Travel
open Repetition (ground)
open Outer (Invertible ob arr)
open Pasting.ComponentsOf (Closed detect)
open Pasting (PartialMap)

open Bisimplex (diag diagMap)

abbrev bundle (S : Shape C) (T : Pre (wreath C)) := core (represent S) T
abbrev lists (S : Shape C) (T : Pre (wreath C)) := core (vertices S) T

def act (T : Pre (wreath C)) (f : Hom A S) : Transform (bundle S T) (bundle A T) :=
  pull (yoneda (represent S) f) T

def model (T : Pre (wreath C)) : Pre (wreath C) where
  obj S := diag (bundle S T)
  act f := diagMap (act T f)
  ident z := Subtype.ext (Label.ext fun t _ =>
    z.val.congr _ _ (Prod.ext (Theta.right t.1) rfl))
  comp f g z := Subtype.ext (Label.ext fun t _ =>
    z.val.congr _ _ (Prod.ext (Theta.assoc t.1 f g) rfl))

abbrev project (S : Shape C) (T : Pre (wreath C)) := diagMap (restriction S T)

theorem lists_kan (k : SegalFibrant B₀.wreathSystem T) (S : Shape C) :
    KanObject (diag (lists S T)) :=
  Bisimplex.diagonal_kan (fibrant k _) (objects_kan k S)

theorem project_kan (k : SegalFibrant B₀.wreathSystem T) (S : Shape C) :
    KanFibration (project S T) :=
  Bisimplex.diagonal_fibration (vertex_injective k S) (vertex_fills k S) (lists_kan k S)

theorem kan (k : SegalFibrant B₀.wreathSystem T) (S : Shape C) :
    KanObject ((model T).obj S) :=
  KanFibration.domain (project_kan k S) (lists_kan k S)

def steady (t : (T.obj S).obj n) (m) : ((obj (represent S) T).obj m).obj n where
  val g _ := (T.act g.1).app t
  natural f g _ := (T.comp f g.1 t).symm

theorem steady_ok (t : (T.obj S).obj n) (m) : (permitted (represent S) T m).has (steady t m) := by
  intro g v u
  let p := (wreath C).last (susp C.pt)
  have e : (arr T).act u ((T.act (mul p g)).app t) =
      (Outer.one T).app ((ob T).act u ((T.act g).app t)) :=
    (congrArg ((arr T).act u) (T.comp p g t).symm).trans
      ((T.act p).natural u ((T.act g).app t)).symm
  exact (congrArg (Invertible (ground T)) e).mpr (Outer.invertible_one _ _)

def enter (T : Pre (wreath C)) : Transform T (model T) where
  val S := ⟨fun t => ⟨_,steady_ok (T := T) (S := S) t _⟩,
    fun u t => Subtype.ext (Label.ext fun g _ => (T.act g.1).natural u t)⟩
  natural f t := Subtype.ext (Label.ext fun g _ => T.comp g.1 f t)

end Travel

end Flow

end Mosaic

end
end Unital

end Positive
end WeakUnits.Theta
