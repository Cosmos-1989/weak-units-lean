module
public import WeakUnits.PresentationStrings
public import WeakUnits.StageObstruction

@[expose] public section

/-! # Restriction of the simplicial replacement to the old sections of each representable -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Replacements

abbrev OuterFrame (B D : Part P) (x : C.Obj) (n : Nat) :=
  {p : Frame D x n // B.has p.label}

def boundaryBar (B D : Part P) : Pre C where
  obj x := {
    obj := OuterFrame B D x
    act u p := ⟨p.val.change u,(congrArg B.has (p.val.label_change u)).mpr p.property⟩
    ident p := Subtype.ext (p.val.ident)
    comp u v p := Subtype.ext (p.val.comp u v) }
  act f := {
    app p := ⟨p.val.pull f,(congrArg B.has (p.val.label_pull f)).mpr (B.stable f p.property)⟩
    natural u p := Subtype.ext ((fullBar D).act f |>.natural u p.val) }
  ident p := Subtype.ext ((fullBar D).ident p.val)
  comp f g p := Subtype.ext ((fullBar D).comp f g p.val)

def includeBar (B D : Part P) : Transform (boundaryBar B D) (fullBar D) :=
  ⟨fun _ => ⟨Subtype.val,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def attachBar (B D : Part P) : Transform (boundaryBar B D) B.asPre.const where
  val _ := ⟨fun p => ⟨_,p.property⟩,fun u p => Subtype.ext (Frame.label_change u p.val)⟩
  natural f p := Subtype.ext (Frame.label_pull f p.val)

theorem include_mono (B D : Part P) : SmallObject.Mono (includeBar B D) :=
  fun _ _ _ _ e => Subtype.ext e

theorem overlap_iff {S : Stage B} {R : Support C} (h : S.Proper R)
    (p : Frame S.domain x n) : B.has p.label ↔ (R.proper p.path.first.src).has p.leg := by
  rw [← h.overlap p.path.first]
  rfl

end Replacements

end WeakUnits.Theta.Attachment
