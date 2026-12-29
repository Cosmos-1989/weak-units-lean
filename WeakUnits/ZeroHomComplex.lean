module
public import WeakUnits.ZeroLocalization

@[expose] public section

/-! # No higher identifications in the complexes of transformations between discrete sets -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise)
open Rect.Multi (truncated)
open Labels (ground groundLabel value complete_ground)
open Rezk.Kan
open Ordinary (Relative RelFun)
open Tamsamani.Zero (Bij)
noncomputable section
namespace Ground
variable {A B D : Model 0}

open Ordinary (Change Zigzag DiagramInverses LocalizedInverses)
open Pasting (HEquiv)

open Pasting (SimpIso)
variable {I J : Type} {m n : Nat}

def eval (u : ((ground I).maps (ground J)).obj m) (x : I) : J :=
  (u.val ()).app (m := m) (x,Pasting.Arrow.ident m)

theorem eval_at (u : ((ground I).maps (ground J)).obj m) (x : I) (s : Pasting.Arrow n m) :
    (u.val ()).app (m := n) (x,s) = eval u x :=
  (u.val ()).natural s (x,Pasting.Arrow.ident m)

def discreteIso (I J : Type) :
    SimpIso (Pasting.discrete (I → J)) ((ground I).maps (ground J)) where
  to := ⟨fun {k} f => Parameters.const (Pasting.simplex k) (Tower.onGround f),fun _ _ => rfl⟩
  inv := ⟨fun u => eval u,fun s u => funext fun x => eval_at u x s⟩
  left _ := rfl
  right u := by
    apply Transform.ext
    rintro ⟨⟩ n ⟨x,s⟩
    exact (eval_at u x s).symm

def functions (A B : Model 0) :
    SimpIso (Pasting.discrete (Arrow A B)) ((display A).obj.maps (display B).obj) where
  to := ⟨fun {k} f => Parameters.const (Pasting.simplex k) (send f),fun _ _ => rfl⟩
  inv := ⟨fun u => (full (A := A) (B := B) (eval u)).choose,by
    intro m n s u
    apply faithful
    exact (full (A := A) (B := B) _).choose_spec.trans
      ((funext fun x => eval_at u x s).trans (full _).choose_spec.symm)⟩
  left f := faithful (full (A := A) (B := B) (underlying f)).choose_spec
  right u := by
    apply Transform.ext
    rintro ⟨⟩ n ⟨x,s⟩
    exact (congrFun (full (A := A) (B := B) (eval u)).choose_spec x).trans
      (eval_at u x s).symm

end Ground
end
end WeakUnits.Cells.Native.Globular
