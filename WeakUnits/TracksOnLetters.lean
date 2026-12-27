module
public import WeakUnits.ChangeAlphabet

@[expose] public section

/-! # Restricting the universal homotopy to a family of prescribed changes -/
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

variable {G K L : U.Ends → Type}

namespace Tracks
variable {Q : Choices K} {b : Scene K Y 0} (T : Tracks Q b)
    (f : ∀ u, G u → K u) (t : Subst G K)

abbrev Codes (Q : Choices K) (f : ∀ u, G u → K u) (t : Subst G K) (g : Sigma G) :=
  Q g.1 (f _ g.2) (t.image _ g.2)

def read (g : Sigma G) := Change.read Q T.motion _ (f _ g.2) (t.image _ g.2)

variable (c : ∀ g, Codes Q f t g)

def choice : ∀ w, G w → Change Q w :=
  fun w x => ⟨f w x,t.image w x,c ⟨w,x⟩⟩

def path := Change.on (Subst.rename (choice f t c)) T.motion

theorem left_end : atEnd (T.path f t c) 0 = Change.on (Subst.rename f) b := by
  change Change.on _ (atEnd T.motion 0) = _
  rw [T.left]
  apply Site.Label.ext
  intro X s _
  exact b.congr _ _ (Subst.nerve_followed (Subst.rename (choice f t c)) (Change.sourceMap Q) s).symm

theorem right_end : atEnd (T.path f t c) 1 = Change.on t b := by
  change Change.on _ (atEnd T.motion 1) = _
  rw [T.right]
  apply Site.Label.ext
  intro X s _
  exact b.congr _ _ (Subst.nerve_followed (Subst.rename (choice f t c)) (Change.targetMap Q) s).symm

theorem lower {X} (s : (pureNerve (two G)).obj X) (h : (Base G).has s) :
    (T.path f t c).val s trivial =
      (Y.obj X).constant ((Change.on (Subst.rename f) b).val s trivial) 1 := by
  rw [← T.left_end f t c]
  exact T.still ((Subst.rename (choice f t c)).nerve.app s) h

theorem reads (g : Sigma G) :
    (T.path f t c).val ((letters₂ G).letter g) trivial = T.read f t g (c g) :=
  T.motion.congr _ _ (read_inj rfl)

end Tracks

end Comparison

end
end WeakUnits.Cells.Plane
