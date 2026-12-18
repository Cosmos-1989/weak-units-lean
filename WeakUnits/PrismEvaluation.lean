module
public import WeakUnits.PrismProjection
public import WeakUnits.DiagramHomotopy

@[expose] public section

/-! # The two evaluations on the marked interval induce homotopic maps -/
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

theorem full (f : Hom A S) (t : Arrow A.len 1) : Above 0 f t := fun _ _ _ => Nat.zero_le _

def pull (T : Pre (wreath C)) (g : Hom D S) : Map (stage T S 0) (stage T D 0) where
  app x :=
    { val := fun f t _ => x.val (mul f g) t (full _ _)
      natural := fun f t _ r => (x.congr (a := full _ _) (b := (full (mul f g) t).pre r)
        (Theta.assoc r f g) rfl).trans (x.natural _ _ _ _)
      marked := fun f t _ e => x.marked _ _ _ (congrArg (fun i : Vtx D.len =>
        (Ordinal.atVertex g.outer i).val) (Fin.ext (a := Ordinal.atVertex f.outer ⟨1,by exact Nat.lt_succ_self 1⟩)
          (b := Ordinal.atVertex f.outer 0) e)) }
  natural _ _ := rfl

def object (T : Pre (wreath C)) : Pre (wreath C) where
  obj S := stage T S 0
  act g := pull T g
  ident x := Label.ext fun f t _ => x.congr (a := full _ t) (b := full _ t) (Theta.right f) rfl
  comp f g x := Label.ext fun r t _ => x.congr (a := full _ t) (b := full _ t) (Theta.assoc r f g) rfl

def constMap (T : Pre (wreath C)) : Transform T (object T) where
  val S := constant T S 0
  natural g x := Label.ext fun f _ _ => T.comp f g x

def view (T : Pre (wreath C)) (i : Fin 2) : Transform (object T) T where
  val S := ⟨fun x => x.val (Theta.unit S) (const i _) (full _ _),fun _ _ => rfl⟩
  natural f x :=
    (x.congr (a := full _ (const i _)) (b := (full (Theta.unit _) (const i _)).pre f)
      ((Theta.left f).trans (Theta.right f).symm) rfl).trans (x.natural _ _ (full _ _) f)

theorem unit_equiv (k : Adequate T) (t : InjectiveFibrant T) (S : Shape C) :
    HEquiv ((constMap T).val S) := by
  apply HEquiv.cancel_right (HEquiv.of_trivial (projection k t S (Nat.zero_le _)))
  exact HEquiv.transport (.of_eq (Pasting.Map.ext fun x => (T.ident x).symm))
    (show HEquiv (Pasting.identity (T.obj S)) from ⟨Pasting.identity _,.refl _,.refl _⟩)

theorem evaluations (k : Adequate T) (t : InjectiveFibrant T) (X : Pre (wreath C)) :
    Homotopic ((view T 0).out X) ((view T 1).out X) := by
  have z := Mor.into_equiv (f := Entire.asMor (constMap T)) (unit_equiv k t)
    (Fibrant.strong (Entire.injective t))
  have r := Mor.out_path (a := Entire.asMor (view T 0)) (b := Entire.asMor (view T 1))
    (z.one rfl) (whole X)
  exact (r.pre (unrestricted X (object T)).to).post (unrestricted X T).inv

end Prism
end
end Unital

end Positive
end WeakUnits.Theta
