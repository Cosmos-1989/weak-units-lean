module
public import WeakUnits.PureGlobeLimit
public import WeakUnits.TransferCore

@[expose] public section

/-! # The limit over inert globes as a simplicial space of maps from the probes -/

namespace WeakUnits.Theta.Positive
open Site
open Pasting (Simp Arrow Map TrivialFibration KanFibration KanObject HEquiv SimpIso)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {x : C.Obj} {n : Nat}

namespace Faces
variable (R : Faces W) (P : Space W) (x : C.Obj)

abbrev probeMaps := (Augmented.probes R.origin x).maps (R.values P)

def expand : Map (Assignment.data R P x) (R.probeMaps P x) where
  app t := {
    val := fun g => {
      app := fun q => (P.obj g.val).act q.2 (t.val g.property q.1.val q.1.property)
      natural := fun u q => ((P.obj g.val).comp u q.2 _).symm }
    natural := fun {b g _} f k q =>
      (congrArg ((P.obj b.val).act q.2)
        (t.compat g.property b.property f q.1.val k q.1.property).symm).trans
        ((P.act f (R.mem _ k)).natural q.2 _).symm }
  natural u t := Mor.ext fun g _ q =>
    (P.obj g.val).comp q.2 u (t.val g.property q.1.val q.1.property)

def atIdentity : Map (R.probeMaps P x) (Assignment.data R P x) where
  app {m} u := {
    val := fun {g} l f k => (u.val ⟨g,l⟩).app (⟨f,k⟩,Arrow.ident m)
    compat := fun {g b} l k p f v w =>
      (u.natural (x := ⟨b,k⟩) (y := ⟨g,l⟩) p v (⟨f,w⟩,Arrow.ident m)).symm }
  natural u t := Assignment.ext fun {g} l f k =>
    (t.val ⟨g,l⟩).natural u (⟨f,k⟩,Arrow.ident _)

def probesIso : SimpIso (Assignment.data R P x) (R.probeMaps P x) where
  to := R.expand P x
  inv := R.atIdentity P x
  left t := Assignment.ext fun {g} l f k => (P.obj g).ident (t.val l f k)
  right t := Mor.ext fun g _ q => ((t.val g).natural q.2 (q.1,Arrow.ident _)).symm

end Faces

end Globes
end
end WeakUnits.Theta.Positive
