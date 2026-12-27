module
public import WeakUnits.ActingUnits

@[expose] public section

/-! # Generator comparison with weak units on the original target -/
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

open PathCode Ribbon
variable {E : (objects O).Ends → Type} {G K : (paths E).Ends → Type}

namespace Values
variable (v : Values (paths E) Y)

variable {X : Pre (theta 2)} (q : Presents X Y) (η : v.Units)

theorem relative_with_units (k : InjectiveFibrant X) (h : Target 2 Y) (c : ContractsPadding E)
    (p : v.Identities q η) {Q : ∀ j, Choices (v.letters j)}
    (T : ∀ j, Tracks (Q j) (v.images j)) (a : Domain G) (f : v.Assignment G) :
    (v.problem a f).Relative :=
  v.relative_of_tracks η T (fun j => v.acts q η k h.fibrant p j (T j)) h c
    (v.unit_test q η k p) a f

end Values

open Theta.Positive.Rect
section
variable {T : Pre (theta 4)} {R : Pre (siteCat 4)}
    (u : Presents T R) (k : Outer.CompleteSegal T) (z : Multi.Top T)
    (v : Values (paths E) (Presents.lower₂ R)) (η : v.Units)
    {Q : ∀ j, Choices (v.letters j)} (H : ∀ j, Tracks (Q j) (v.images j))
    (p : v.Identities u.lower.lower η) (c : ContractsPadding E)
include u k z H p c

theorem relative_on_factors (a : Domain G) (f : v.Assignment G) :
    a.terms.Relative (v.maps a f) :=
  v.relative_with_units u.lower.lower η
    (Outer.UnitPaths.Globe.segal (Outer.UnitPaths.Globe.segal k.fibrant)).injective
    (u.degree₂ k z) c p H a f

theorem relative_on_nerve (f : v.Assignment G) :
    PathRestriction.All (select (Presents.lower₂ R) (top (letters₂ G).core)) (v.interpreted f) :=
  v.whole f (relative_on_factors u k z v η H p c (Domain.all G) f)

end

end Comparison

end
end WeakUnits.Cells.Plane
