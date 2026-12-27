module
public import WeakUnits.LargeCylinderLift

@[expose] public section

/-! # Strict sections by lifting a zigzag of simplicial homotopies -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {D : Space.{z} n}
    {f : Hom X Y} {i : Fin 2} {S : Part B}

variable (h : FibreMap f)
include h

theorem FibreMap.moves {u v : Hom B Y} (w : Homotopic u v) :
    ∀ (a : Hom B X), a.comp f = u →
      ∃ b : Hom B X, b.comp f = v ∧ Homotopic a b := by
  have lift {s t : Hom B Y} (r : Homotopic s t) :
      (∀ a : Hom B X, a.comp f = s → ∃ b : Hom B X, b.comp f = t ∧ Homotopic a b) ∧
      (∀ b : Hom B X, b.comp f = t → ∃ a : Hom B X, a.comp f = s ∧ Homotopic b a) := by
    induction r with
    | refl => exact ⟨fun x e => ⟨x,e,.refl _⟩,fun x e => ⟨x,e,.refl _⟩⟩
    | edge g =>
      constructor
      · intro a e
        obtain ⟨m,l,r⟩ := Data.plain (i := 0) ⟨a,g,e⟩ h
        exact ⟨evaluate m 1,congrArg (Hom.comp (atEnd 1 B)) r,.of_edge m l rfl⟩
      intro b e
      obtain ⟨m,l,r⟩ := Data.plain (i := 1) ⟨b,g,e⟩ h
      exact ⟨evaluate m 0,congrArg (Hom.comp (atEnd 0 B)) r,.symm (.of_edge m rfl l)⟩
    | symm _ a => exact a.symm
    | trans _ _ a b =>
      constructor
      · intro x g
        obtain ⟨y,e,r⟩ := a.1 x g
        obtain ⟨z,l,t⟩ := b.1 y e
        exact ⟨z,l,r.trans t⟩
      intro x g
      obtain ⟨y,e,r⟩ := b.2 x g
      obtain ⟨z,l,t⟩ := a.2 y e
      exact ⟨z,l,r.trans t⟩
  exact (lift w).1

theorem FibreMap.section_of {g : Hom Y X} (w : Homotopic (g.comp f) (Hom.id Y)) :
    ∃ s : Hom Y X, s.comp f = Hom.id Y ∧ Homotopic g s :=
  h.moves w g rfl

end
end WeakUnits.Rezk.Kan
