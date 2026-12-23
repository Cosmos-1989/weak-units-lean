module
public import WeakUnits.NerveContraction

@[expose] public section

/-! # A cone on a reflective full subcategory contracts the ambient nerve -/
namespace WeakUnits.Bar
open Ordinary
variable {J : Category.{0,0}} (P : J.Obj → Prop)

/-- Universal arrows into the full subcategory selected by a predicate. -/
structure Reflection (a : J.Obj) where
  obj : J.Obj
  visible : P obj
  enter : J.Hom a obj
  extend : ∀ {x}, P x → ∀ f : J.Hom a x, ∃ u, J.mul enter u = f
  unique : ∀ {x}, P x → ∀ {u v : J.Hom obj x}, J.mul enter u = J.mul enter v → u = v

namespace Reflection
variable {P} {a : J.Obj}

def here (e : P a) : Reflection (J := J) P a where
  obj := a
  visible := e
  enter := J.one _
  extend _ f := ⟨f,J.left f⟩
  unique _ u v e := (J.left u).symm.trans (e.trans (J.left v))

noncomputable section
variable (R : ∀ a, Reflection (J := J) P a)

def action {a b} (f : J.Hom a b) :=
  ((R a).extend (R b).visible (J.mul f (R b).enter)).choose

theorem step {a b} (f : J.Hom a b) :
    J.mul (R a).enter (action R f) = J.mul f (R b).enter :=
  ((R a).extend (R b).visible _).choose_spec

def functor : Fun J J where
  obj a := (R a).obj
  map := action R
  one a := (R a).unique (R a).visible
    ((step R (J.one a)).trans ((J.left _).trans (J.right _).symm))
  mul := by
    intro a b c f g
    apply (R a).unique (R c).visible
    rw [step,J.assoc,← step R g,← J.assoc,← step R f,J.assoc]

def unit : Change (ident J) (functor R) := ⟨fun a => (R a).enter,fun f => (step R f).symm⟩

def contracts (x : J.Obj) (send : ∀ y, P y → J.Hom x y)
    (k : ∀ y, P y → ∀ f g : J.Hom x y, f = g) : Contracts J :=
  Contracts.cone (unit R) (x := x) ⟨fun a => send _ (R a).visible,fun {_ b} _ =>
    k _ (R b).visible _ _⟩

end
end Reflection
end WeakUnits.Bar
