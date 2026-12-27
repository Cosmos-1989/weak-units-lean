module
public import WeakUnits.GlobeRowIsomorphism

@[expose] public section

/-! # Identifying the iterated pullback with the limit on all inert globes -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Pasting (Simp Map KanObject KanFibration TrivialFibration HEquiv Over)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {P : Space W} {Z K : Simp}
variable {E : Space W.step} {A : Boundary E Z} {n m : Nat} {x y : C.Obj}
variable {R : Faces W} {g b : C.Obj} {S : Shape C}
open Boundary (SpaceEdge)

namespace Presentation

def evaluate (l : R.system.globe x) (P : Space W) :
    Map (Assignment.data R P x) (P.obj x) :=
  ⟨fun t => t.val l (C.unit x) (R.system.inert_id x),fun _ _ => rfl⟩

theorem recover (l : R.system.globe x) (t : Assignment R P x n) :
    (Assignment.read R P x).app ((evaluate l P).app t) = t :=
  Assignment.ext fun h f k =>
    (t.compat l h f (C.unit x) k (R.system.inert_id x)).trans (t.at_eq (C.right f))

def basic (B : Boundary P Z) (l : R.system.globe x) : Presentation R B x (point (B.level x)) where
  project := evaluate l P
  one _ := fun {s t} e => (recover l s).symm.trans
    ((congrArg (Assignment.read R P x).app e).trans (recover l t))
  onto _ t := ⟨(Assignment.read R P x).app t,P.ident t⟩
  outer {_} t {_} h f k := (congrArg (B.proj _).app
      ((t.compat l h f _ k (R.system.inert_id x)).trans (t.at_eq (C.right f))).symm).trans
    (B.fixed f (R.mem _ k) _)
  direct := Pasting.Map.ext fun t => P.ident t

def all : ∀ (d : Nat) {P : Space (site d)} {Z : Simp} (B : Boundary P Z) (x : (theta d).Obj),
    Presentation (levels d) B x (limit d B x)
  | 0, _, _, B, x => basic B (x := x) trivial
  | d+1, _, _, B, x => next (A := B) (S := x) (based d)
      (fun j => all d B.suspended (Shape.slot x j))

theorem equiv (d : Nat) {P : Space (site d)} {Z : Simp} (B : Boundary P Z)
    (x : (theta d).Obj) :
    HEquiv (Assignment.read (levels d) P x) ↔ HEquiv (limit d B x).read.map := by
  let i := all d B x
  have w : HEquiv i.project := .of_trivial (TrivialFibration.of_bijective i.one i.onto)
  rw [← i.direct]
  exact ⟨fun h => h.comp w,HEquiv.cancel_right w⟩

end Presentation

end Globes
end
end WeakUnits.Theta.Positive
