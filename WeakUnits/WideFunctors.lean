module
public import WeakUnits.PositiveSpaces

@[expose] public section

/-! # Change of indexing category for positive spaces -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

open Pasting (Simp Map PartialMap TrivialFibration)
variable {W : Wide C} {K : SetPre C} {T : Pre C}

variable {D E : Cat} {V : Wide D} {U : Wide E} {P Q R : Space V}

/-- A functor of the ambient categories preserving the specified wide subcategories. -/
structure Index (W : Wide C) (V : Wide D) extends Fun C D where
  keep : ∀ {x y} {f : C.hom x y}, W.has f → V.has (map f)

def Index.seq (F : Index W V) (G : Index V U) : Index W U where
  obj x := G.obj (F.obj x)
  map f := G.map (F.map f)
  ident x := by rw [F.ident,G.ident]
  comp f g := by rw [F.comp,G.comp]
  keep u := G.keep (F.keep u)

def Space.pull (P : Space V) (F : Index W V) : Space W where
  obj x := P.obj (F.obj x)
  act f h := P.act (F.map f) (F.keep h)
  ident := by
    intro x n t
    have e (f : D.hom (F.obj x) (F.obj x)) (a : V.has f) (b : f = D.unit (F.obj x)) :
        (P.act f a).app t = t := by subst f; exact P.ident _
    exact e _ _ (F.ident _)
  comp := by
    intro x y z n f g h k t
    refine (P.comp _ _ _ _ _).trans ?_
    have e {a b : D.hom (F.obj x) (F.obj z)} (u : V.has a) (v : V.has b) (w : a = b) :
        (P.act a u).app t = (P.act b v).app t := by cases w; rfl
    exact e _ _ (F.comp f g).symm

def Mor.pull (a : Mor P Q) (F : Index W V) : Mor (P.pull F) (Q.pull F) :=
  ⟨fun x => a.val (F.obj x),fun f h t => a.natural (F.map f) (F.keep h) t⟩

theorem pull_ident (F : Index W V) (T : Pre D) :
    (restrict V T).pull F = restrict W (T.pull F.toFun) := rfl

theorem Mor.pull_weak {a : Mor P Q} (h : ∀ x, TrivialFibration (a.val x)) (F : Index W V) :
    ∀ x, TrivialFibration ((a.pull F).val x) := fun x => h (F.obj x)

end Positive
end WeakUnits.Theta
