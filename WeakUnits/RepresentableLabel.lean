module
public import WeakUnits.RepresentableAxis

@[expose] public section

/-! # The core label of each crossed target slot -/

namespace WeakUnits.Theta.Strings.Representable
open Site Collapse.Wreath
open Pasting (Arrow)
noncomputable section
variable {C D : Cat} {S : Support C} {F : Fun C D} {X : Shape C} {Y : Shape D}
  {x y : C.Obj}

open Support.Wreath (inner_eq)

variable (p : Data S F X Y) (c : ConstantOn S)
    (i : Fin X.len) (j : Fin Y.len) (w : Cross (axis p c) i j)

abbrev lower (F : Fun C D) (Y : Shape D) (j : Fin Y.len) :=
  (yo (C := D) (Y.slot j)).pull F

def innerLabel (w : Cross (axis p c) i j) :
    Label (S.core (X.slot i)) (lower F Y j) where
  val := fun g h => (col p i g h).inner (0 : Fin 1) j (hits p c i j g h w)
  natural := by
    intro x y f g h
    have e : col p i (C.mul f g) ((S.core _).stable f h) =
        mul (F.onHom (up f)) (col p i g h) := (p.col i).natural f g h
    have m : Cross (F.onHom (up f)).outer (0 : Fin 1) (0 : Fin 1) := self _
    have l := hits p c i j g h w
    exact (inner_eq e _ j _ (compose_cross m l)).trans
      (component (F.onHom (up f)) (col p i g h) _ _ j m l _)

def Local (S : Support C) (F : Fun C D) (Y : Shape D) :=
  ∀ j, StrictSegal S (lower F Y j)

variable (k : Local S F Y)

def chosen (k : Local S F Y) (w : Cross (axis p c) i j) :=
  ((k j (X.slot i)).onto (innerLabel p c i j w)).choose

def assemble (p : Data S F X Y) (c : ConstantOn S) (k : Local S F Y) :
    Hom (F.onShape X) Y :=
  ⟨axis (X := X) (Y := Y) p c,fun (i : Fin X.len) (j : Fin Y.len) (h : Cross (axis p c) i j) =>
    (chosen p c i j k h).point⟩

theorem restrict_inner (g : C.hom x (X.slot i)) (h : (S.core _).has g) :
    D.mul (F.map g) ((assemble p c k).inner i j w) =
      (col p i g h).inner (0 : Fin 1) j (hits p c i j g h w) :=
  ((chosen p c i j k w).repr g).trans
    (Label.at_eq ((k j (X.slot i)).onto (innerLabel p c i j w)).choose_spec _ h)

end
end WeakUnits.Theta.Strings.Representable
