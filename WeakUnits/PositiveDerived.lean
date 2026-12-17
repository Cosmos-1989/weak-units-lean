module
public import WeakUnits.PositiveComma

@[expose] public section

/-! # The contraction computing derived positive left Kan extension (Lemma 7.3) -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

variable {W : Wide C} {b : C.Obj}

namespace Forms
open Runs
variable (F : Forms W)

open Pasting (Simp Map)
variable (P : Space W) {Q R : Space W} {T : Pre C}

noncomputable def splitBar (x : C.Obj) :
    (F.augmentation P x).Split where
  base := F.startPoint P
  over := by
    rintro n ⟨y,f,h,t⟩
    exact F.place_reduced P h t
  natural _ _ := rfl
  initial s := ⟨F.liftSimplex P s,F.simplex_unique P s⟩

noncomputable def compare (x : C.Obj) : Map (diagram P x).hocolim ((F.lan P).obj x) :=
  (F.augmentation P x).project

noncomputable def retractBar (x : C.Obj) : Pasting.Contraction (F.compare P x) :=
  (F.splitBar P x).contraction

variable {P}

theorem derived (n) (P : Space (site n)) :
    (∀ (T : Pre (theta n)) (a : Mor P (restrict (site n) T)),
      ∃ l : Transform ((thetaForms n).lan P) T, (thetaForms n).back l = a ∧
        ∀ u, (thetaForms n).back u = a → u = l) ∧
    (∀ (Q : Space (site n)) (a : Mor P Q), (∀ x m, Function.Injective (@(a.val x).app m)) →
      ∀ x m, Function.Injective (@(((thetaForms n).map a).val x).app m)) ∧
    (∀ x, Nonempty (Pasting.Contraction ((thetaForms n).compare P x))) :=
  ⟨fun _ a => (thetaForms n).adjunction a,fun _ a h => (thetaForms n).mono a h,
    fun x => ⟨(thetaForms n).retractBar P x⟩⟩

end Forms
end Positive
end WeakUnits.Theta
