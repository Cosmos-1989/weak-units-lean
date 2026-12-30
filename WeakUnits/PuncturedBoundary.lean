module
public import WeakUnits.PuncturedFrames
public import WeakUnits.EnrichedAttachment

@[expose] public section

/-! # The proper sieve inside the simplicial replacement of the punctured diagram -/
namespace WeakUnits.Theta.Presentation
open Site CutMaps CutMaps.Nerve Descent
open Pasting (Simp Arrow)
noncomputable section
variable {C : Cat} {S : Support C} {X : SetPre C} {A : Part X} {I : Thin}
    (D : Presentation S A I) (H : Collapse C S) {m n k : Nat} {x y z : C.Obj}

variable (B : Part X)

abbrev Slice (x : C.Obj) (n : Nat) := {p : Frame D x n // B.has p.label}

def sliced : Pre C where
  obj x := {
    obj := D.Slice B x
    act u p := ⟨p.val.change u,(congrArg B.has (p.val.label_change u)).mpr p.property⟩
    ident p := Subtype.ext (p.val.ident H)
    comp u v p := Subtype.ext (p.val.comp H u v) }
  act f := {
    app p := ⟨p.val.pull f,(congrArg B.has (p.val.label_pull f)).mpr (B.stable f p.property)⟩
    natural u p := Subtype.ext ((D.fullBar H).act f |>.natural u p.val) }
  ident p := Subtype.ext ((D.fullBar H).ident p.val)
  comp f g p := Subtype.ext ((D.fullBar H).comp f g p.val)

abbrev OuterFrame (D : Presentation S A I) (x : C.Obj) (n : Nat) := D.Slice A x n

def boundaryBar := D.sliced H A

def includeBar : Transform (D.boundaryBar H) (D.fullBar H) :=
  ⟨fun _ => ⟨Subtype.val,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def attachBar : Transform (D.boundaryBar H) A.asPre.const where
  val _ := ⟨fun p => ⟨_,p.property⟩,fun u p => Subtype.ext (Frame.label_change u p.val)⟩
  natural f p := Subtype.ext (Frame.label_pull f p.val)

theorem include_mono : SmallObject.Mono (D.includeBar H) :=
  fun _ _ _ _ e => Subtype.ext e

end
end WeakUnits.Theta.Presentation
