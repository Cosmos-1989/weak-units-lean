module
public import WeakUnits.CoreTests
public import WeakUnits.VerticalComponents
public import WeakUnits.FullComponents

@[expose] public section

/-! # Full subpresheaves on a union of components of the object space -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace ObjectPart
open Pasting (Sub)
open Pasting.ComponentsOf (Closed detect)
noncomputable section
variable (U : Sub (X.obj C.pt))

def allowed (x : C.Obj) : Sub (X.obj x) where
  has t := ∀ g : C.hom C.pt x, U.has ((X.act g).app t)
  stable := by
    intro m n u t h g
    exact (congrArg U.has ((X.act g).natural u t)).mpr (U.stable u (h g))

def obj : Pre C where
  obj x := (allowed U x).toSimp
  act f :=
    { app := fun t => ⟨(X.act f).app t.val,fun g =>
        (congrArg U.has (X.comp g f t.val)).mpr (t.property (C.mul g f))⟩
      natural := fun u t => Subtype.ext ((X.act f).natural u t.val) }
  ident t := Subtype.ext (X.ident t.val)
  comp f g t := Subtype.ext (X.comp f g t.val)

def incl : Transform (obj U) X :=
  ⟨fun x => (allowed U x).incl,fun _ _ => rfl⟩

theorem ext {a b : Transform Y (obj U)} (e : a.thenMap (incl U) = b.thenMap (incl U)) :
    a = b :=
  Transform.ext fun x _ t => Subtype.ext (congrArg (fun g => (Transform.val g x).app t) e)

theorem at_point (v : ((obj U).obj C.pt).obj n) : U.has ((incl U).val C.pt |>.app v) :=
  (congrArg U.has (X.ident v.val)).mp (v.property (C.unit _))

def factor (f : Transform Y X) (h : ∀ {m} (v : (Y.obj C.pt).obj m), U.has ((f.val C.pt).app v)) :
    Transform Y (obj U) where
  val _ :=
    { app := fun t => ⟨_,fun g => (congrArg U.has (f.natural g t)).mp (h _)⟩
      natural := fun u t => Subtype.ext ((f.val _).natural u t) }
  natural g t := Subtype.ext (f.natural g t)

theorem closed (h : Closed U) (x) : Closed (allowed U x) :=
  fun {_ _ t v} e a g => h (((X.act g).quotient_natural t).trans
    ((congrArg (X.act g).components e).trans ((X.act g).quotient_natural v).symm)) (a g)

theorem full (h : Closed U) (x) :
    Pasting.Degeneracy.Full ((incl U).val x) (X.obj x).quotient :=
  ⟨fun _ _ _ e => Subtype.ext e,fun t v e => ⟨⟨v,closed U h _ e.symm t.property⟩,rfl⟩⟩

theorem injective (h : Closed U) (k : InjectiveFibrant X) : InjectiveFibrant (obj U) := by
  intro Y Z f m t a
  obtain ⟨b,e⟩ := k f m t (a.thenMap (incl U))
  have g : ∀ {n} (v : (Z.obj C.pt).obj n), U.has ((b.val C.pt).app v) := by
    apply detect (S := (f.val C.pt).range) (t _) h
    rintro n _ ⟨v,rfl⟩
    exact (congrArg U.has (congrArg (fun k => (Transform.val k C.pt).app v) e)).mpr
      (at_point U ((a.val _).app v))
  exact ⟨factor U b g,ext U e⟩

end
end ObjectPart

end Positive
end WeakUnits.Theta
