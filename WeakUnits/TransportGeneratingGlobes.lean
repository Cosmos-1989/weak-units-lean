module
public import WeakUnits.TransportPureFactors

@[expose] public section

/-! # Transport of atomic families and their boundary attachments -/
namespace WeakUnits.Theta.Indexed.Computads
open Site Positive Positive.PureSite
open Positive.PureSite.Term (Cell Direct Closed sections)
open Positive.PureSite.Extension
open Cells Cells.Plane Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open CellLevel Bundle
noncomputable section
variable {n : Nat} {L : CellLevel n} {P Q A B : Four.{0}}
    {I O : Type} {U V : SetPre (siteCat n)}

open Positive.PureSite.Term (AtomicFamily Presentation skeletonOf)

theorem atom_image (e : SetIso U V) {D : Cell V → Prop} {G : Cell U → Prop}
    (a : AtomicFamily G) (k : ∀ x, G x ↔ D (e.to.app x)) : AtomicFamily D := by
  intro x d t
  have h : G (e.inv.app x) := (k _).mpr (by rw [e.right]; exact d)
  exact a h ⟨t.src,t.high,t.nonglobe,e.inv.app t.label,
    (e.inv.natural _ _).symm.trans (congrArg e.inv.app t.value)⟩

theorem core_image (e : SetIso U V) {D : Cell V → Prop} {G : Cell U → Prop}
    (a : AtomicFamily G) (k : ∀ x, G x ↔ D (e.to.app x)) :
    Extension.image e (sections a.closed) = sections (atom_image e a k).closed := by
  have h : G = fun x => D (e.to.app x) := funext fun x => propext (k x)
  subst G
  exact sections_image e _

namespace Adjoin
variable (X : Adjoin L P)

def generator (z : Cell (L.hi.nerve X.out)) :=
  ∃ i : X.labels, L.disk (X.attach.val i) = z

abbrev base (a : AtomicFamily X.generator) := sections a.closed

def globes (a : AtomicFamily X.generator) :
    Site.Globes (skeletonOf (L.hi.nerve X.out)) (X.base a)
      ((bound (n+1)).sk (peak (n+1))) (Subtype X.generator) :=
  a.globes

end Adjoin

end
end WeakUnits.Theta.Indexed.Computads
