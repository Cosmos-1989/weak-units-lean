module
public import WeakUnits.FourMarkedDecoding

@[expose] public section

/-! # Inverse operations between marked transformations and strict arrows -/
namespace WeakUnits.Cells.DefinitionSeven
open Ordinary (Relative RelFun DiagramInverses)
open Native.FourNerve
open Recursive
noncomputable section
open Native
open Rewriting.Construction.Tower.Replacement (withHoms)
open Rezk.Kan (RelativeIso)
open Theta.Positive
namespace Decode
variable {A B C : Structure}
abbrev Natural (A B : Structure) := Marking.Hom (marks A.val) (marks B.val)

def encode (f : Arrow A B) : Natural A B := marked f.property.unital

def decode (u : Natural A B) : Arrow A B :=
  ⟨strictMap u.map,(carries A.property B.property u.map).mp u.keep⟩

theorem encode_decode (u : Natural A B) : encode (decode u) = u :=
  Marking.Hom.ext (onNerve_strictMap u.map)

theorem decode_encode (f : Arrow A B) : decode (encode f) = f :=
  Subtype.ext (strictMap_onNerve f.val)

theorem bijective : Function.Injective (encode (A := A) (B := B)) ∧
    Function.Surjective (encode (A := A) (B := B)) :=
  ⟨fun f g e => (decode_encode f).symm.trans ((congrArg decode e).trans
    (decode_encode g)),fun u => ⟨decode u,encode_decode u⟩⟩

theorem encode_id (A : Structure) :
    encode (id A) = Marking.Hom.unit (marks A.val) :=
  Marking.Hom.ext (onNerve_id A.val)

theorem encode_seq (f : Arrow A B) (g : Arrow B C) :
    encode (seq f g) = (encode f).seq (encode g) :=
  Marking.Hom.ext (onNerve_seq f.val g.val)

theorem weak (u : Natural A B) : source.weak (decode u) ↔
    Realization.Pointwise (Realization.send u) := by
  have z := (decode u).property.realization
  change source.weak (decode u) ↔ Realization.Pointwise (Realization.send (encode (decode u))) at z
  rw [encode_decode] at z
  exact z

end Decode
end
end WeakUnits.Cells.DefinitionSeven
