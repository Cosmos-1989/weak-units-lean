module
public import WeakUnits.LowerTransport

@[expose] public section

/-! # The comparison source of a pair of interpretations of a free alphabet -/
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
variable {Y : Pre (siteCat 2)}

variable {G K L : U.Ends → Type}

/-- Each side can use a different alphabet of values, with the boundary
    of each value pulled back to the same one-dimensional layer. -/
structure Values (U : Layer (objects O).next) (Y : Pre (siteCat 2)) where
  letters : Fin 2 → U.Ends → Type
  images : ∀ j, (space (full (pureNerve (two (letters j)))) Y).obj 0

structure Domain (G : U.Ends → Type) where
  has : Alphabet.Word (two G) → Prop
  closed : Closed has
  generators : ∀ ⦃x⦄, (letters₂ G).generated x → has x

namespace Domain
variable (a : Domain G)

abbrev terms := Panel.Family a.closed a.generators

abbrev marked : Domain (Tagged G) where
  has := Term.inverse (erase G).nerve a.has
  closed := Term.closed_inverse (erase G).nerve a.closed
  generators := includes a.generators

abbrev all (G : U.Ends → Type) : Domain G where
  has _ := True
  closed := Alphabet.universe_closed
  generators _ _ := trivial

abbrev lift (D : Widths U) (w : a.terms.New) : a.marked.terms.New :=
  Wiring.Address.lift D a.closed a.generators w

end Domain

namespace Values
variable (v : Values U Y)

abbrev Assignment (G : U.Ends → Type) := ∀ j w, G w → v.letters j w

variable (a : Domain G) (f : v.Assignment G)

def maps (j : Fin 2) : (space (sections a.closed) Y).obj 0 where
  val s _ := (v.images j).val ((Subst.rename (f j)).nerve.app s) trivial
  natural g s _ := ((v.images j).congr trivial trivial
    ((Subst.rename (f j)).nerve.natural g s)).trans ((v.images j).natural g _ _)

abbrev problem := (letters₂ G).problem a.closed a.generators (v.maps a f)

def mark : v.Assignment (Tagged G) := fun j w t => f j w t.1

theorem marked_maps : v.maps a.marked (v.mark f) =
    fun j => Term.pulledMap (erase G).nerve a.closed (v.maps a f j) := by
  funext j
  apply Site.Label.ext
  intro X s _
  exact (v.images j).congr _ _ (Subst.nerve_rename (G := Tagged G) (fun _ t => t.1) (f j) s)

end Values

end Comparison

end
end WeakUnits.Cells.Plane
