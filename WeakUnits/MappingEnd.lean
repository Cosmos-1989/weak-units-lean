module
public import WeakUnits.RightExtension
public import WeakUnits.FunctionComplex

@[expose] public section

/-! # The bifunctor computing a coherent mapping space on a wide subcategory -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Ran
variable {P Q R : Space W} {Y T : Space V} {z : C.Obj}

open Pasting (functions)
open Pasting.Functions (change)
variable {L : Space V} {s t u : D.Obj} {l : Nat}

def mapping (X Y : Space V) : Bar.Bifunctor (Rect.params V) where
  obj a b := functions (X.obj b) (Y.obj a)
  res f g := change (X.act g.val g.property) (Y.act f.val f.property)
  unit t := Pasting.Map.ext fun x => (Y.ident _).trans (congrArg
    (fun v => t.app (v,x.2)) (X.ident x.1))
  comp f _ i _ t := Pasting.Map.ext fun x => (Y.comp _ _ _ _ _).trans
    (congrArg (fun v => (Y.act _ (V.comp f.property i.property)).app (t.app (v,x.2)))
      (X.comp _ _ _ _ _))

def contramap (a : Mor L Y) (T : Space V) :
    Bar.Bifunctor.NatMap (mapping Y T) (mapping L T) where
  val _ b := Pasting.Functions.pre (a.val b) _
  natural := by
    intro a' b x y n f g t
    apply Pasting.Map.ext
    intro m s
    exact congrArg (fun z => (T.act f.val f.property).app (t.app (z,s.2)))
      (a.natural g.val g.property s.1).symm

def into (L : Space V) (b : Mor Y T) :
    Bar.Bifunctor.NatMap (mapping L Y) (mapping L T) where
  val a _ := Pasting.Functions.post _ (b.val a)
  natural f _ _ := Pasting.Map.ext fun _ => b.natural f.val f.property _

def derived (X Y : Space V) : Simp := (mapping X Y).hoend

end Ran
end Positive
end WeakUnits.Theta
