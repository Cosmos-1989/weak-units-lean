module
public import WeakUnits.TrackRepresentatives
public import WeakUnits.RecolourSheets

@[expose] public section

/-! # Images of padded generators as vertical actions by two rectangular sheets -/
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

variable (η : v.Units) (f : v.Assignment G)

def unitsAt (j : Fin 2) (_ : Nat) : Ink (v.letters j) := fun _ e => η j _ (.atWire e)

def padded (R : Paths.Amount G) (j : Fin 2) : Subst G (v.letters j) :=
  (Adjoin.pad R).followed (Subst.rename (v.extend η f j))

def Acts (j : Fin 2) (Q : Choices (v.letters j)) :=
  ∀ w (x : v.letters j w) (y : Terms (v.letters j) w) (m n : Nat),
    Wrap (v.unitsAt η j) (v.unitsAt η j) m n (Tile.symbol x) ⟨w,y⟩ → Nonempty (Q w x y)

theorem operates (R : Paths.Amount G) (j : Fin 2) (g : Sigma G) :
    Wrap (v.unitsAt η j) (v.unitsAt η j) (R.inlet g) (R.outlet g)
      (Tile.symbol (f j _ g.2)) ((v.padded η f R j).act (Tile.symbol g.2)) := by
  rw [padded,Subst.act_followed]
  exact Wrap.rename (v.extend η f j) (Adjoin.made R g.2)

theorem choices (R : Paths.Amount G) (j : Fin 2) {Q : Choices (v.letters j)}
    (l : v.Acts η j Q) (g : Sigma G) : Nonempty (Tracks.Codes Q (f j) (v.padded η f R j) g) :=
  l _ _ _ _ _ (v.operates η f R j g)

variable (a : Domain G) (w : a.terms.New) (R : Paths.Amount G)

variable (h : ¬ (letters₂ (Adjoin G)).generated ((Adjoin.pad R).word w.val))

theorem new_face (j : Fin 2) :
    a.cut w (Change.on (v.padded η f R j) (v.images j)) =
      (v.insert η f a w R h).faces j := by
  apply Site.Label.ext
  intro X s _
  exact (v.images j).congr _ _ (Subst.nerve_followed _ _ s)

theorem ends (j : Fin 2) :
    Tracks.ends (f j) (v.padded η f R j) a w (v.images j) =
      Globes.pair ((v.problem a f).faces w j) ((v.insert η f a w R h).faces j) :=
  congrArg (Globes.pair ((v.problem a f).faces w j)) (v.new_face η f a w R h j)

end Values

end Comparison

end
end WeakUnits.Cells.Plane
