module
public import WeakUnits.GlobeLabelTransfer

@[expose] public section

/-! # Transport along equivalences at all prescribed pairs -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag Change)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
open WeakUnits.Cells Collapse.Wreath Outer
namespace GlobeLabels
variable {B : Type} {d n : Nat} {S : Signature B d} {A : Layer S}

/-- Pointwise equivalences of families with their complete endpoints. -/
structure Comparison (X Y : B → Pre (theta n)) where
  map : ∀ b, Transform (X b) (Y b)
  left : ∀ b, CompleteSegal (X b)
  right : ∀ b, CompleteSegal (Y b)
  equiv : ∀ b, Realization.Pointwise (map b)

namespace Comparison
variable {X Y : B → Pre (theta n)}

def push (e : Comparison X Y) (l : Names A X) : Names A Y :=
  fun b x => ((e.map b).val (theta n).pt).app (l b x)

theorem reads (e : Comparison X Y) {R : Parallel A} {l : Names A X} (h : Reads R l) :
    Reads R (e.push l) := by
  intro b
  have k := transport (e.equiv b (theta n).pt) (x := l b) (y := e.push l b)
    (fun _ => rfl) (fun v => by
      obtain ⟨x,r⟩ := (h b).onto v
      exact ⟨x,Pasting.connectedBy_iff.mp r⟩)
  refine ⟨fun i j => ?_,k.onto⟩
  exact ((h b).detects i j).trans (Pasting.connectedBy_iff.trans (k.detects i j))

/-- Restrict the comparison to the two *specified* vertices of each hom. -/
def inside {X Y : B → Pre (theta (n+1))} (e : Comparison X Y) (l : Names A X) :
    Comparison (rooms l) (rooms (e.push l)) where
  map b := DK.onHom (e.map b.wall) (l _ b.src) (l _ b.tgt)
  left b := (e.left b.wall).hom _ _
  right b := (e.right b.wall).hom _ _
  equiv b := ((DK.criterion (e.map b.wall) (e.left _) (e.right _)).mp
    (e.equiv b.wall)).2 (l _ b.src) (l _ b.tgt)

end Comparison

end GlobeLabels
end
end WeakUnits.Theta.Direct
