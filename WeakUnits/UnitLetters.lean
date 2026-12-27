module
public import WeakUnits.OldGeneratorPaths

@[expose] public section

/-! # One additional generator at each generating wire and its boundary test -/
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

/-- One formal loop at each generating one-cell. -/
inductive Loops (E : (objects O).Ends → Type) : (paths E).Ends → Type where
  | atWire (e : Sigma E) : Loops E (loop e)

def blank (e : Sigma E) := (letters₂ (Loops E)).letter ⟨_,Loops.atWire e⟩

def embed (a : Sigma G) (side : Bool) (d i : Nat) :
    ∀ w, Loops E w → Adjoin G w
  | _,.atWire e => .extra a side d i e

def restrictLower (u : Subst G K) {n} (g : (space (Base K) Y).obj n) :
    (space (Base G) Y).obj n where
  val s h := g.val (u.nerve.app s) h
  natural t s h := (g.congr _ ((Base K).stable t (s := u.nerve.app s) h)
    (u.nerve.natural t s)).trans (g.natural t _ _)

theorem move_restrict (u : Subst G K) {n} (g : (space (Base K) Y).obj n) :
    move u (restrictLower u g) = g := by
  apply Site.Label.ext
  intro X s h
  exact g.congr _ h (forward u _ _)

theorem rim_restrict (u : Subst G K) (q : Alphabet.Word (two G))
    {n} (g : (space (Base K) Y).obj n) :
    rimAt (u.word q) g = rimAt q (restrictLower u g) := by
  have e := rim_move u u q (restrictLower u g)
  rw [move_restrict] at e
  exact e

namespace Values
variable (v : Values (paths E) Y)

abbrev Units := v.Assignment (Loops E)

variable (η : v.Units)

def extend (f : v.Assignment G) : v.Assignment (Adjoin G)
  | j, _, .old g => f j _ g
  | j, _, .extra _ _ _ _ e => η j _ (.atWire e)

def bottom (f : v.Assignment G) (j : Fin 2) : (space (Base G) Y).obj 0 :=
  (select Y (Domain.all G).terms.initial).app (v.maps (Domain.all G) f j) |>
    (select Y (show Below (Base G) (letters₂ G).core from fun _ h =>
      ⟨h.1,fun t => (h.2 t).elim⟩)).app

def UnitTest := ∀ l : (space (Base (Loops E)) Y).obj 1,
  (∀ j, v.bottom η j = atEnd l j) → ∀ e, v.Along η (blank e) l

end Values

end Comparison

end
end WeakUnits.Cells.Plane
