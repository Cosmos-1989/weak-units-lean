module
public import WeakUnits.StrictInput
public import WeakUnits.LabelledPadding

@[expose] public section

/-! # Relative comparison in degree two for strict maps to two presentations of a complete target -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Wiring.Address
open PureSite.Term (Closed sections skeletonOf on_skeleton)
open Pasting.Arc (atEnd Joins)
namespace Comparison

open AtThree (truncate)
open Native.String (bead point)
open Thicken (front raise)
variable {R : Pre (siteCat 4)} {G : U.Ends → Type}

open PathCode Ribbon Theta.Positive.Rect
namespace StrictInput
variable {T : Pre (theta 4)} {R : Pre (siteCat 4)}
    {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
    (u : Presents T R) (k : Outer.CompleteSegal T) (z : Multi.Top T)
    (F : Fin 2 → StrictInput G R) (h : ∀ j, AtThree.Coverage (F j).label)

abbrev sides := fun j => (F j).toStrictSide
abbrev interpretations := StrictSide.valuesOf (sides F)
abbrev assignments : (interpretations F).Assignment G := fun j => (F j).assign

def onDomain (a : Domain G) (j : Fin 2) : (space (sections a.closed) (Presents.lower₂ R)).obj 0 :=
  (select (Presents.lower₂ R) (top (sections a.closed))).app (F j).scene

theorem evaluated (a : Domain G) :
    onDomain F a = (interpretations F).maps a (assignments F) := by
  funext j
  exact Site.Label.ext fun t _ => (F j).agrees t

theorem all_evaluated :
    (fun j => (F j).scene) = (interpretations F).interpreted (assignments F) := by
  funext j
  exact Site.Label.ext fun t _ => (F j).agrees t

include u k z h

theorem relative (a : Domain G) : a.terms.Relative (onDomain F a) := by
  rw [evaluated]
  exact by_replacements u k z (interpretations F) (Q := fun j => (sides F j).types)
    (fun j => (sides F j).replacements) (fun j => (sides F j).covers (h j))
    (StrictSide.loops (sides F) h) (contracts_padding E) a (assignments F)

theorem on_all :
    PathRestriction.All (select (Presents.lower₂ R) (top (letters₂ G).core))
      (fun j => (F j).scene) := by
  rw [all_evaluated]
  apply (interpretations F).whole
  have d := relative u k z F h (Domain.all G)
  rw [evaluated] at d
  exact d

theorem comparison₂ (g : (space (letters₂ G).core (Presents.lower₂ R)).obj 1)
    (e : ∀ j, (select (Presents.lower₂ R) (top (letters₂ G).core)).app (F j).scene =
      Pasting.Arc.atEnd g j) :
    Pasting.Fillers.Acyclic (Indexed.Extensions
      (select (Presents.lower₂ R) (top (letters₂ G).core)) (fun j => (F j).scene) g) := by
  intro L W
  exact on_all u k z F h g e W

end StrictInput

end Comparison

end
end WeakUnits.Cells.Plane
