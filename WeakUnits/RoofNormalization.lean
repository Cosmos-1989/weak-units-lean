module
public import WeakUnits.Ordinary

@[expose] public section

/-! # Normalizing a word when denominators are stable under base change -/
namespace WeakUnits.Ordinary.Relative
universe u v
variable {C : Relative.{u,v}} {A B D E : C.Obj}
    {P : ∀ {a b : C.Obj}, C.Hom a b → Prop}

/-- A single span representing a prescribed arrow of a localization. -/
def Roof (C : Relative.{u,v}) (P : ∀ {a b : C.Obj}, C.Hom a b → Prop)
    {a b : C.Obj} (z : C.loc.Hom a b) : Prop :=
  ∃ d : C.Obj, ∃ (u : C.Hom d a) (v : C.Hom d b), P u ∧ C.loc.mul (C.embed.map u) z = C.embed.map v

/-- The last field concerns only formal inverses, never arbitrary words. -/
structure Denominators (C : Relative.{u,v}) (P : ∀ {a b : C.Obj}, C.Hom a b → Prop) : Prop where
  ident : ∀ a, P (C.one a)
  comp : ∀ {a b c} {u : C.Hom a b} {v : C.Hom b c}, P u → P v → P (C.mul u v)
  square : ∀ {a b c} (u : C.Hom a c) (v : C.Hom b c), P v →
    ∃ d, ∃ (s : C.Hom d a) (t : C.Hom d b), P s ∧ C.mul s u = C.mul t v
  undo : ∀ {a b} (u : C.Hom a b) (w : C.weak u), Roof C P (C.invert u w).inv

namespace Denominators
variable (h : Denominators C P)
include h

theorem join {x : C.loc.Hom A B} {y : C.loc.Hom B D}
    (e : Roof C P x) (k : Roof C P y) : Roof C P (C.loc.mul x y) := by
  obtain ⟨i,u,v,l,z⟩ := e
  obtain ⟨j,s,t,r,w⟩ := k
  obtain ⟨a,f,g,m,n⟩ := h.square v s r
  refine ⟨a,C.mul f u,C.mul g t,h.comp m l,?_⟩
  erw [C.embed.mul,C.loc.assoc,← C.loc.assoc (C.embed.map u),z,
    ← C.loc.assoc,← C.embed.mul,n,C.embed.mul,C.loc.assoc,w,C.embed.mul]
  rfl

theorem roof (z : C.loc.Hom A B) : Roof C P z := by
  refine Quotient.inductionOn z ?_
  intro t
  clear z
  induction t with
  | arrow f =>
    exact ⟨_,C.one _,f,h.ident _,C.loc.left (C.embed.map f)⟩
  | undo f w => exact h.undo f w
  | join x y i j => exact h.join i j

end Denominators

end WeakUnits.Ordinary.Relative
