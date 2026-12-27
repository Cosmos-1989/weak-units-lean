module
public import WeakUnits.FiniteTowerCategory
public import WeakUnits.TruncatedLayers

@[expose] public section

/-! # The relative realization functor on finite globular towers -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section

open Tower (Strict)
open Tower.Strict (Marked)
variable {n : Nat}
variable {X Y Z : Model n} {u : Strict (FaceMap.ident (initial n)) X.val Y.val}

open Rect.Multi (truncated Top)

theorem top (X : Model n) : Top (X.val.real PUnit.unit) := by
  cases n with
  | zero => exact Labels.zero_shape X.val.marks _
  | succ n => exact X.property.truncated _

namespace Arrow

def send (p : Arrow X Y) : Transform (X.val.real .unit) (Y.val.real .unit) :=
  Marked.action p.marked .unit

theorem send_pack (e : Marked u) : send (pack (X := X) (Y := Y) e) = Marked.action e .unit :=
  congrArg Realization.send (Marking.Hom.ext
    (congrArg (fun j : Strict (FaceMap.ident (initial n)) X.val Y.val =>
      j.onNerve.mor PUnit.unit) (read_pack (X := X) (Y := Y) e)))

theorem identity (X : Model n) : send (id X) = Transform.id (X.val.real .unit) :=
  (send_pack (Marked.id X.val)).trans (Marked.action_id X.val _)

theorem compose (p : Arrow X Y) (q : Arrow Y Z) :
    send (p.seq q) = p.send.thenMap q.send :=
  (send_pack (u := p.read.seq q.read) (Marked.comp p.marked q.marked)).trans
    (Marked.action_comp p.marked q.marked _)

theorem natural (p : Arrow X Y) :
    (X.val.label .unit).seq (arrow (site n) p.send) =
      (p.read.onNerve.mor .unit).seq (Y.val.label .unit) :=
  Marked.natural p.marked _

theorem criterion (p : Arrow X Y) : Realization.Pointwise p.send ↔ p.read.DK :=
  Iff.trans ⟨fun k _ => k,fun k => k .unit⟩ (Strict.criterion X.property Y.property p.marked)

end Arrow

def realization (n : Nat) : Ordinary.RelFun (source n) (truncated n).source where
  obj X := ⟨X.val.real .unit,X.val.complete .unit,top X⟩
  map := Arrow.send
  one := Arrow.identity
  mul := Arrow.compose
  weak p := (Arrow.criterion p).mpr

theorem reflects (p : (source n).Hom X Y) :
    (truncated n).source.weak ((realization n).map p) ↔ (source n).weak p :=
  Arrow.criterion p

end
end WeakUnits.Cells.Native.Globular
