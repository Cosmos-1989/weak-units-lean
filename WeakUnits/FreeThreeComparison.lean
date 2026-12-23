module
public import WeakUnits.FreeGlobularSource

@[expose] public section

/-! # The three-dimensional case of relative comparison for a common replacement -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

open Theta.Positive.PureSite Diagram
namespace FreeSource
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next} {W : Layer V.next}

variable {T : Pre (theta 4)} {R : Pre (siteCat 4)}
    (u : Presents T R) (k : Outer.CompleteSegal T) (v : Rect.Multi.Top T)
    (G : V.Ends → Type)
include u k v

/-- One can keep every presentation of any family closed under proper factors
    and containing the chosen generators. -/
theorem relative_comparison₃ {D : Alphabet.Word (three G) → Prop}
    (f : PureSite.Term.Closed D) (i : ∀ ⦃x⦄, (letters₃ G).generated x → D x)
    (e : Fin 2 → (space (PureSite.Term.sections f) (Presents.lower₃ R)).obj 0) :
    ((letters₃ G).family f i).Relative e :=
  (letters₃ G).relative f i e (u.degree₃ k v)

/-- The fibre over the specified path on the lower skeleton and the actual
    generating globes admits every simplicial boundary filler. -/
theorem comparison₃ (e : Fin 2 → (space (full (pureNerve (three G))) (Presents.lower₃ R)).obj 0)
    (g : (space (letters₃ G).core (Presents.lower₃ R)).obj 1)
    (h : ∀ j, (select (Presents.lower₃ R) (top (letters₃ G).core)).app (e j) =
      Pasting.Arc.atEnd g j) :
    Pasting.Fillers.Acyclic (Indexed.Extensions
      (select (Presents.lower₃ R) (top (letters₃ G).core)) e g) := by
  intro L W
  exact (letters₃ G).on_all (u.degree₃ k v) e g h W

theorem relative_comparison₂_of_existence (H : U.Ends → Type)
    {D : Alphabet.Word (two H) → Prop} (f : PureSite.Term.Closed D)
    (i : ∀ ⦃x⦄, (letters₂ H).generated x → D x)
    (e : Fin 2 → (space (PureSite.Term.sections f) (Presents.lower₂ R)).obj 0)
    (l : ∀ w, ((letters₂ H).family f i).ExistsAt e w) :
    ((letters₂ H).family f i).Relative e :=
  (letters₂ H).relative_of_existence f i e (u.degree₂ k v) l

end FreeSource

end Native
end
end WeakUnits.Cells
