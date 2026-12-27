module
public import WeakUnits.PaddedChanges

@[expose] public section

/-! # Relative comparison for two-dimensional free sources under the remaining tests -/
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

abbrev interpreted (f : v.Assignment G) (j : Fin 2) :=
  Change.on (Subst.rename (f j)) (v.images j)

theorem whole (f : v.Assignment G)
    (r : (v.problem (Domain.all G) f).Relative) :
    PathRestriction.All (select Y (top (letters₂ G).core)) (v.interpreted f) := by
  have h (U : Part (pureNerve (two G))) (p : U = sections Alphabet.universe_closed)
      (i : Below (letters₂ G).core U) :
      PathRestriction.All (select Y i) (fun j => (select Y (top U)).app (v.interpreted f j)) := by
    subst U
    exact r
  exact h _ Alphabet.whole.symm _

end Values

open Theta.Positive.Rect
section
variable {T : Pre (theta 4)} {R : Pre (siteCat 4)}
    (u : Presents T R) (k : Outer.CompleteSegal T) (z : Multi.Top T)
    (v : Values (paths E) (Presents.lower₂ R)) (η : v.Units)
    {Q : ∀ j, Choices (v.letters j)} (H : ∀ j, Tracks (Q j) (v.images j))
    (l : ∀ j, v.Acts η j (Q j)) (p : v.UnitTest η) (c : ContractsPadding E)
include u k z H l p c

theorem factor_closed (a : Domain G) (f : v.Assignment G) :
    a.terms.Relative (v.maps a f) :=
  v.relative_of_tracks η H l (u.degree₂ k z) c p a f

theorem all_terms (f : v.Assignment G) :
    PathRestriction.All (select (Presents.lower₂ R) (top (letters₂ G).core)) (v.interpreted f) :=
  v.whole f (factor_closed u k z v η H l p c (Domain.all G) f)

end

end Comparison

end
end WeakUnits.Cells.Plane
