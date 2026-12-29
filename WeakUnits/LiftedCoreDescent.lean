module
public import WeakUnits.ConnectedGeneratorLifts
public import WeakUnits.CoreAssembly

@[expose] public section

/-! # Descent of a labelling to the core of a quotient, independent of all chosen lifts -/
namespace WeakUnits.Theta.Dimension
open Site Collapse
open Collapse.Wreath Strings
open Pasting (Arrow)
noncomputable section
namespace Quotients
variable {n : Nat} {x y z w g : (theta n).Obj} {X Y : SetPre (theta n)}

variable {p : (theta n).hom x y} (hp : Split p) {a : X.obj x}
  (h : Respects (yo y) X p a)

def chosen (hp : Split p) (i : (theta n).hom g y) (hg : (Support.thetaSystem n).globe g)
    (u : (Support.thetaSystem n).inert i) : (theta n).hom g x :=
  (lift_globe p hp i hg u).choose

theorem properties (i : (theta n).hom g y) (hg : (Support.thetaSystem n).globe g)
    (u : (Support.thetaSystem n).inert i) :
    (Support.thetaSystem n).inert (chosen hp i hg u) ∧
    (theta n).mul (chosen hp i hg u) p = i :=
  (lift_globe p hp i hg u).choose_spec

include hp h in
theorem independent (i : (theta n).hom g y) (hg : (Support.thetaSystem n).globe g)
    (u : (Support.thetaSystem n).inert i)
    (f : (theta n).hom g x) (hf : (Support.thetaSystem n).inert f)
    (e : (theta n).mul f p = i) :
    X.res (chosen hp i hg u) a = X.res f a :=
  connected hp hg (F := fun t => X.res t a) (sides h g) _ _
    (properties hp i hg u).1 hf ((properties hp i hg u).2.symm ▸ u)
    ((properties hp i hg u).2.trans e.symm)

def descend (hp : Split p) (h : Respects (yo y) X p a) :
    Expansion.Core (Support.thetaSystem n) y X where
  val i hg u := X.res (chosen hp i hg u) a
  res := by
    intro g t i j hg ht u v r e
    have hr : (Support.thetaSystem n).inert r :=
      (Support.thetaSystem n).inert_cancel v (e.symm ▸ u)
    rw [X.comp]
    apply independent hp h _ _ _
    · exact (Support.thetaSystem n).inert_mul hr (properties hp j ht v).1
    rw [(theta n).assoc,(properties hp j ht v).2,e]

include hp h in
theorem build (k : StrictSegal (Support.thetaSystem n) X) :
    ∃ b : X.obj y, ∀ {g} (f : (theta n).hom g x),
      (Support.thetaSystem n).globe g → (Support.thetaSystem n).inert f →
      (Support.thetaSystem n).inert ((theta n).mul f p) →
      X.res f (X.res p b) = X.res f a := by
  obtain ⟨b,e⟩ := (descend hp h).build k
  refine ⟨b,?_⟩
  intro g f hg hf u
  rw [X.comp]
  exact (e _ hg u).trans (independent hp h _ hg u f hf rfl)

end Quotients
end
end WeakUnits.Theta.Dimension
