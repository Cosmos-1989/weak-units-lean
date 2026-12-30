module
public import WeakUnits.SegalStringAttachment

@[expose] public section

/-! # The subpresheaf on the old labels and the active principal section -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Replacements

abbrev Principal (B D : Part P) (x : C.Obj) (n : Nat) :=
  {s : RelativeEntry B D x n // D.has s.label}

def principal (B D : Part P) : Pre C where
  obj x := {
    obj := Principal B D x
    act u p := ⟨p.val.change u,p.property⟩
    ident _ := rfl
    comp _ _ _ := rfl }
  act f := ⟨fun p => ⟨p.val.pull f,D.stable f p.property⟩,fun _ _ => rfl⟩
  ident p := Subtype.ext (p.val.unit)
  comp f g p := Subtype.ext (p.val.mul f g)

def intoPartial (B D : Part P) : Transform (principal B D) (partialResolution B D) :=
  ⟨fun _ => ⟨Subtype.val,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def collapse (B D : Part P) : Transform (principal B D) D.asPre.const :=
  ⟨fun _ => ⟨fun p => ⟨p.val.label,p.property⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩

def includePrevious (w : Below B D) : Transform B.asPre.const (principal B D) where
  val x := ⟨fun p => ⟨((previous B D).val x).app p,w _ p.property⟩,
    fun u p => Subtype.ext (((previous B D).val x).natural u p)⟩
  natural f p := Subtype.ext ((previous B D).natural f p)

def simplify (w : Below B D) : Transform (partialResolution B D) (resolution D) where
  val _ := ⟨fun p => ⟨p.label,fun h => p.trace (fun e => h (w _ e))⟩,fun _ _ => rfl⟩
  natural _ _ := rfl

abbrev constantPart (D : Part P) : Transform D.asPre.const (resolution D) :=
  Attachment.previous (B := D) (D := D) (fun _ => id)

theorem fixed_principal (w : Below B D) :
    (intoPartial B D).thenMap (simplify w) = (collapse B D).thenMap (constantPart D) :=
  Transform.ext fun _ _ p => Entry.old_ext rfl p.property

theorem intoPartial_mono (B D : Part P) : SmallObject.Mono (intoPartial B D) :=
  fun _ _ _ _ e => Subtype.ext e

theorem previous_into (w : Below B D) :
    (includePrevious w).thenMap (intoPartial B D) = previous B D := rfl

theorem previous_collapse (w : Below B D) :
    (previous B D).thenMap (simplify w) = Attachment.previous w :=
  Transform.ext fun _ _ p => Entry.old_ext rfl (w _ p.property)

end Replacements

end WeakUnits.Theta.Attachment
