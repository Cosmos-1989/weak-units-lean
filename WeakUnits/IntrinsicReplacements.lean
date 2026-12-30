module
public import WeakUnits.UniversalHigherExtensions
public import WeakUnits.ChangedStrictMaps

@[expose] public section

/-! # Replacing exactly the generating faces of a given free source -/
namespace WeakUnits.Theta.Indexed.Computads
open Site Positive Positive.PureSite
open Positive.PureSite.Term (Cell Direct Closed sections)
open Positive.PureSite.Extension
open Cells Cells.Plane Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open CellLevel Bundle
noncomputable section
variable {n : Nat} {L : CellLevel n} {P Q A B : Four.{0}}
    {I O : Type} {U V : SetPre (siteCat n)}

open Positive.PureSite.Term (AtomicFamily)
namespace Adjoin
open Assignment Canonical
variable {S : Four.{0}} (Y : Adjoin at₂ S)
open Cells.Plane.Comparison
variable {T : Pre (theta 4)} {R : Pre (siteCat 4)}
open Pasting.Arc (atEnd Joins)

variable (a : StrictMap Y.out P)

/-- Every new value has exactly the image of the original boundary. -/
abbrev NewValues := ∀ i : Y.labels, P.two.X (a.one.next.map (Y.attach.val i).1)

def EquivalentValues (t : Y.NewValues a) : Prop :=
  ∀ i, P.rel2 _ (a.two.val _ (Y.attach.val i).2) (t i)

def altered (t : Y.NewValues a) : Assignment at₂ Y.border P where
  inc := Y.attach.inc.seq a
  val i := ⟨_,t i⟩
  side i := (Y.attach.push a).side i

/-- Extend the changed assignment by the supplied universal property. -/
def replaceFaces (t : Y.NewValues a) : StrictMap Y.out P :=
  Classical.choose (Y.universal (Y.altered a t))

theorem replacement_law (t : Y.NewValues a) :
    Y.attach.push (Y.replaceFaces a t) = Y.altered a t :=
  (Classical.choose_spec (Y.universal (Y.altered a t))).1

theorem replacement_unique (t : Y.NewValues a) (f : StrictMap Y.out P) :
    f = Y.replaceFaces a t ↔ Y.attach.push f = Y.altered a t :=
  ⟨fun h => h.symm ▸ Y.replacement_law a t,
    fun h => (Classical.choose_spec (Y.universal (Y.altered a t))).2 f h⟩

theorem replacement_base (t : Y.NewValues a) :
    Y.attach.inc.seq (Y.replaceFaces a t) = Y.attach.inc.seq a :=
  congrArg Assignment.inc (Y.replacement_law a t)

theorem replacement_face (t : Y.NewValues a) (i : Y.labels) :
    move (Y.replaceFaces a t).two (Y.attach.val i) = ⟨_,t i⟩ :=
  congrArg (fun u => u.val i) (Y.replacement_law a t)

end Adjoin

end
end WeakUnits.Theta.Indexed.Computads
