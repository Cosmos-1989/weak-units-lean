module
public import WeakUnits.PaddedInduction
public import WeakUnits.GeneratorCoverage

@[expose] public section

/-! # One alphabet for the simultaneous changes at all two-dimensional generators -/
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

abbrev Scene (G : U.Ends → Type) (Y : Pre (siteCat 2)) (n : Nat) :=
  (space (full (pureNerve (two G))) Y).obj n

abbrev Terms (K : U.Ends → Type) := (free U.next K).X
abbrev Choices (K : U.Ends → Type) := ∀ w, K w → Terms K w → Type

structure Change (Q : Choices K) (w : U.Ends) where
  source : K w
  target : Terms K w
  cell : Q w source target

namespace Change
variable (Q : Choices K)

def sourceMap : Subst (Change Q) K := Subst.rename (fun _ x => x.source)
def targetMap : Subst (Change Q) K := ⟨fun _ x => x.target⟩

def on {n} (f : Subst G K) (b : Scene K Y n) : Scene G Y n where
  val s _ := b.val (f.nerve.app s) trivial
  natural g s _ := (b.congr _ _ (f.nerve.natural g s)).trans (b.natural g _ _)

def endpoints (b : Scene K Y 0) (w : U.Ends) (x : K w) (y : Terms K w) :=
  Globes.pair (b.val ((letters₂ K).letter ⟨w,x⟩) trivial) (b.val (Panel.disk ⟨w,y⟩) trivial)

def fixing (b : Scene K Y 0) (w : U.Ends) (x : K w) :=
  (space boundary Y).constant ((evaluate Y boundary).app
    (b.val ((letters₂ K).letter ⟨w,x⟩) trivial)) 1

def read (H : Scene (Change Q) Y 1) (w : U.Ends) (x : K w) (y : Terms K w)
    (c : Q w x y) : (Y.obj (peak 2)).obj 1 :=
  H.val ((letters₂ (Change Q)).letter ⟨_,⟨x,y,c⟩⟩) trivial

end Change

/-- A homotopy on the free alphabet of changes relative to the lower skeleton.
    The coverage condition refers only to one globe at a time. -/
structure Tracks (Q : Choices K) (b : Scene K Y 0) where
  motion : Scene (Change Q) Y 1
  left : atEnd motion 0 = Change.on (Change.sourceMap Q) b
  right : atEnd motion 1 = Change.on (Change.targetMap Q) b
  still : ∀ {X} (s : (pureNerve (two (Change Q))).obj X), (Base (Change Q)).has s →
    motion.val s trivial = (Y.obj X).constant ((atEnd motion 0).val s trivial) 1
  covers : ∀ w x y, Indexed.Hits (evaluate Y boundary) (Change.endpoints b w x y)
    (Change.fixing b w x) (Change.read Q motion w x y)

end Comparison

end
end WeakUnits.Cells.Plane
