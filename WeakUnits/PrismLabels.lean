module
public import WeakUnits.PrismFace

@[expose] public section

/-! # The simplicial set of labels on each stage of a marked prism -/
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

namespace Prism
open Pasting.Cylinder (const)
open Repetition (Term disk Adequate sub)
variable {T X : Pre (wreath C)} {j : Nat}

structure Label (T : Pre (wreath C)) (S : Shape C) (j n : Nat) where
  val : ∀ {A} (f : Hom A S) (t : Arrow A.len 1), Above j f t → (T.obj A).obj n
  natural : ∀ {A D} (f : Hom A S) (t : Arrow A.len 1) (h : Above j f t) (g : Hom D A),
    val (mul g f) (g.outer.comp t) (h.pre g) = (T.act g).app (val f t h)
  marked : ∀ (f : Hom (susp C.pt) S) (t) (h : Above j f t), f.outer.last = f.outer.first →
    (Outer.one T).saturation.has (val f t h)

namespace Label
variable {x y : Label T S j n}

theorem ext (h : ∀ {A} (f : Hom A S) t a, x.val f t a = y.val f t a) : x = y := by
  cases x
  cases y
  cases funext fun A => funext fun f => funext fun t => funext (@h A f t)
  rfl

def move (u : Arrow m n) (x : Label T S j n) : Label T S j m where
  val f t h := (T.obj _).act u (x.val f t h)
  natural f t h g := (congrArg ((T.obj _).act u) (x.natural f t h g)).trans
    ((T.act g).natural _ _).symm
  marked f t h e := (Outer.one T).saturation.stable u (x.marked f t h e)

theorem congr (x : Label T S j n) {f g : Hom A S} {t v : Arrow A.len 1}
    {a : Above j f t} {b : Above j g v} (e : f = g) (l : t = v) :
    x.val f t a = x.val g v b := by
  subst g
  subst v
  rfl

end Label

def stage (T : Pre (wreath C)) (S : Shape C) (j : Nat) : Simp where
  obj n := Label T S j n
  act := Label.move
  ident _ := Label.ext fun _ _ _ => (T.obj _).ident _
  comp _ _ _ := Label.ext fun _ _ _ => (T.obj _).comp _ _ _

def skip (T : Pre (wreath C)) (S : Shape C) (j : Nat) : Map (stage T S j) (stage T S (j+1)) where
  app x := ⟨fun f t h => x.val f t h.lower,fun f t h g => x.natural f t h.lower g,
    fun f t h => x.marked f t h.lower⟩
  natural _ _ := rfl

theorem always (f : Hom A S) (j : Nat) : Above j f (const 0 _) :=
  fun _ _ h => (Nat.zero_ne_one h).elim

def floor (T : Pre (wreath C)) (S : Shape C) (j : Nat) : Map (stage T S j) (T.obj S) where
  app x := x.val (Theta.unit S) _ (always _ _)
  natural _ _ := rfl

def constant (T : Pre (wreath C)) (S : Shape C) (j : Nat) : Map (T.obj S) (stage T S j) where
  app x :=
    { val := fun f _ _ => (T.act f).app x
      natural := fun _ _ _ _ => (T.comp _ _ _).symm
      marked := by
        intro f t h e
        have z := (congrArg (fun r => (T.act r).app x) (constant_iff f e)).trans
          (T.comp _ _ _).symm
        exact (congrArg (Outer.one T).saturation.has z).mpr (Pasting.Map.sat _ _) }
  natural u x := Label.ext fun f _ _ => (T.act f).natural u x

def last (T : Pre (wreath C)) (S : Shape C) :
    Pasting.SimpIso (stage T S (S.len+1)) (T.obj S) where
  to := floor T S _
  inv := constant T S _
  right _ := T.ident _
  left x := Label.ext fun f _ h =>
    (x.natural _ _ (always (Theta.unit S) _) f).symm.trans
      (x.congr (Theta.right f) (top h).symm)

end Prism
end
end Unital

end Positive
end WeakUnits.Theta
