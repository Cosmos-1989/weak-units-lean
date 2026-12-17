module
public import WeakUnits.PositiveForms
public import WeakUnits.RunRange

@[expose] public section

/-! # Choosing a common reduced inner target for each maximal constant run -/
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

abbrev Alphabet (X : Shape C) := fun i => Key (X.slot i)

noncomputable def colors (f : Hom X Z) : Profile f.outer (Alphabet X) :=
  fun i j h => F.code (f.inner i j h)

def Reduced (f : Hom X Z) :=
  Support.Ordinal.Active f.outer ∧
  (∀ i j h, F.reduced (f.inner i j h)) ∧ Separated (F.colors f)

variable {u : Arrow X.len k} {r : Arrow k Z.len}

abbrev Entries (X Z : Shape C) (o : Arrow X.len Z.len) :=
  ∀ i j, Cross o i j → C.hom (X.slot i) (Z.slot j)

theorem letter (a : Support.Ordinal.Active u) (b : Increasing r)
    (g : Entries X Z (u.comp r))
    (q : ∀ v, Occurs r v ↔ Mark (F.colors (Hom.mk (X := X) (Y := Z) _ g)) v) (j : Fin k) :
    ∃ y : C.Obj, ∀ i, ∀ h : Cross u i j, ∃ d : C.hom (X.slot i) y,
      F.reduced d ∧ ∀ l (w : Cross r j l), F.code (g i l (compose_cross h w)) = ⟨y,d⟩ := by
  obtain ⟨i,h⟩ := Support.Ordinal.onto a j
  obtain ⟨v,w⟩ := b.hits j
  let d := g i v (compose_cross h w)
  refine ⟨F.dest d,?_⟩
  intro i' h'
  obtain rfl := same_slot h' h
  exact ⟨F.head d,F.normal d,fun l z => constant _ q h z w⟩

theorem heads (a : Support.Ordinal.Active u) (b : Increasing r)
    (g : Entries X Z (u.comp r))
    (q : ∀ v, Occurs r v ↔ Mark (F.colors (Hom.mk (X := X) (Y := Z) _ g)) v) :
    ∃ Y : Fin k → C.Obj, ∃ d : Entries X (Shape.mk k Y) u,
      (∀ i j h, F.reduced (d i j h)) ∧ ∀ i j l (h : Cross u i j) (w : Cross r j l),
        F.code (g i l (compose_cross h w)) = ⟨Y j,d i j h⟩ := by
  let t := F.letter a b g q
  exact ⟨fun j => (t j).choose,fun i j h => ((t j).choose_spec i h).choose,
    fun i j h => ((t j).choose_spec i h).choose_spec.1,
    fun i j l h w => ((t j).choose_spec i h).choose_spec.2 l w⟩

end Forms
end Positive
end WeakUnits.Theta
