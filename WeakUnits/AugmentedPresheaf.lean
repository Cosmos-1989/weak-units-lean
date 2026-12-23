module
public import WeakUnits.PureSupportSystem

@[expose] public section

/-! # Presheaves on the allowed subcategory extended by the empty space -/
namespace WeakUnits.Theta.Positive
open Site
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}

namespace Augmented

variable {P Q : Space W} {X Y : Pre (cat W)}

def obj (P : Space W) : Option C.Obj → Simp
  | none => Pasting.discrete Empty
  | some x => P.obj x

def act (P : Space W) : ∀ {x y}, Arr W x y → Map (obj P y) (obj P x)
  | _, none, _ => ⟨fun t => Empty.elim t, fun _ t => Empty.elim t⟩
  | none, some _, f => nomatch f
  | some _, some _, f => P.act f.val f.property

def presheaf (P : Space W) : Pre (cat W) where
  obj := obj P
  act := act P
  ident := by
    intro x n t
    cases x with
    | none => cases t
    | some => exact P.ident t
  comp := by
    intro x y z n f g t
    cases z with
    | none => cases t
    | some z =>
      cases y with
      | none => cases g
      | some y =>
        cases x with
        | none => cases f
        | some => exact P.comp _ _ f.property g.property t

def map (f : Mor P Q) : Transform (presheaf P) (presheaf Q) where
  val := fun
    | none => Pasting.identity _
    | some x => f.val x
  natural := by
    intro x y n g t
    cases y with
    | none => cases t
    | some y =>
      cases x with
      | none => cases g
      | some => exact f.natural g.val g.property t

def forget (X : Pre (cat W)) : Space W where
  obj x := X.obj (put W x)
  act f h := X.act (arr f h)
  ident := X.ident
  comp f g h k := X.comp (arr f h) (arr g k)

def forgetMap (f : Transform X Y) : Mor (forget X) (forget Y) :=
  ⟨fun x => f.val (put W x),fun g h => f.natural (arr g h)⟩

def out (f : Mor P (forget X)) : Transform (presheaf P) X where
  val := fun
    | none => ⟨fun t => Empty.elim t, fun _ t => Empty.elim t⟩
    | some x => f.val x
  natural := by
    intro x y n g t
    cases y with
    | none => cases t
    | some y =>
      cases x with
      | none => cases g
      | some => exact f.natural g.val g.property t

theorem forget_weak {f : Transform X Y} (w : ∀ x, HEquiv (f.val x)) :
    (forgetMap f).Weak := fun x => w (put W x)

end Augmented
end
end WeakUnits.Theta.Positive
