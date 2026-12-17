module
public import WeakUnits.SliceFunctor

@[expose] public section

/-! # The homotopy right Kan extension as a simplicial presheaf -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Ran
variable {P Q R : Space W} {Y T : Space V} {z : C.Obj}

def value (F : Index V W) (Y : Space V) (x : C.Obj) :=
  Slice.diagram F x Y

theorem congr {s t : Bar.String (Slice.cat F x) m} (b : Bar.Cone (value F Y x) (simplex n))
    (u : Arrow m n) (e : s = t) : HEq (b.val s u) (b.val t u) := by
  subst t
  rfl

def extend (F : Index V W) (Y : Space V) : Space W where
  obj x := (value F Y x).limit
  act f h := (value _ _ _).restrict (Slice.post F f h)
  ident := by
    intro x n a
    apply Bar.Cone.ext
    intro m p u
    exact eq_of_heq (congr a u (congrArg p.post (Slice.post_unit F x)))
  comp := by
    intro x y z n f g h k a
    apply Bar.Cone.ext
    intro m p u
    exact eq_of_heq (congr a u (congrArg p.post (Slice.post_mul F f g h k)))

def unit (F : Index V W) (P : Space W) : Mor P (extend F (P.pull F)) where
  val x :=
    { app := fun t => Boundary.cone F t
      natural := fun v t => Bar.Cone.ext fun p u => congrArg
        (P.act p.first.arrow p.first.pos).app ((P.obj x).comp u v t) }
  natural := by
    intro x y n f h t
    refine Bar.Cone.ext fun p u => ?_
    exact (congrArg (P.act p.first.arrow p.first.pos).app ((P.act f h).natural u t).symm).trans
      (P.comp _ _ _ _ _)

def map (F : Index V W) (a : Mor Y T) : Mor (extend F Y) (extend F T) where
  val x := Bar.Diagram.NatMap.onLimit (P := value F Y x) (Q := value F T x)
    ⟨fun p => a.val p.src,fun g t => a.natural g.leg g.mem t⟩
  natural _ _ _ := rfl

theorem unit_natural (F : Index V W) (a : Mor P Q) :
    (unit F P).seq (map F (a.pull F)) = a.seq (unit F Q) :=
  Mor.ext fun x _ t => Bar.Cone.ext fun p u =>
    (a.natural p.first.arrow p.first.pos _).trans
      (congrArg (Q.act p.first.arrow p.first.pos).app ((a.val x).natural u t))

end Ran
end Positive
end WeakUnits.Theta
