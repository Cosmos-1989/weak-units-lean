module
public import WeakUnits.PrincipalStringFibre

@[expose] public section

/-! # Attaching the principal globe with no injectivity condition on the boundary labelling -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage
open Replacements (principal includePrevious intoPartial)
variable (S : Stage B)

def wall : Site.NatMap S.sphere.asPre B.asPre where
  app p := ⟨P.res p.val S.globe.label,p.property⟩
  natural f p := Subtype.ext (P.comp f p.val S.globe.label).symm

def land : Site.NatMap (yo S.globe.src) S.domain.asPre where
  app f := ⟨P.res f S.globe.label,.inr ⟨f,rfl⟩⟩
  natural f p := Subtype.ext (P.comp f p S.globe.label).symm

def oldMap : Site.NatMap B.asPre S.domain.asPre :=
  ⟨fun p => ⟨p.val,S.old _ p.property⟩,fun _ _ => rfl⟩

theorem wall_mono : SmallObject.Mono S.sphere.embed.const :=
  fun _ _ _ _ h => Subtype.ext h

theorem attach_globe :
    SmallObject.Attachment S.sphere.embed.const S.wall.const S.land.const S.oldMap.const where
  comm := Transform.ext fun _ _ _ => Subtype.ext rfl
  mono := fun x _ _ _ h => Subtype.ext (congrArg (fun p : S.domain.asPre.obj x => p.val) h)
  cover p := by
    rcases p.property with h|⟨f,h⟩
    · exact Or.inl ⟨⟨_,h⟩,Subtype.ext rfl⟩
    exact Or.inr ⟨f,Subtype.ext h⟩
  boundary f s e := ⟨⟨f,(congrArg B.has (congrArg Subtype.val e)).mpr s.property⟩,rfl⟩
  separate f g e h :=
    Atomic.single S.atomic f g (fun w => h ⟨⟨_,w⟩,Subtype.ext rfl⟩) (congrArg Subtype.val e)

theorem globe_pushout :
    SmallObject.Pushout S.sphere.embed.const S.wall.const S.land.const S.oldMap.const :=
  S.attach_globe.pushout

abbrev ends := BoundaryTensor.base S.sphere (nerve S.punctured)
abbrev forget := BoundaryTensor.collapse S.sphere (nerve S.punctured)

theorem ends_forget : S.ends.thenMap S.forget = S.sphere.embed.const := rfl

theorem tube_commutes :
    S.tubeMap.thenMap (Replacements.collapse B S.domain) = S.forget.thenMap S.land.const := rfl

theorem old_commutes :
    (includePrevious S.old).thenMap (Replacements.collapse B S.domain) = S.oldMap.const := rfl

end Stage

end WeakUnits.Theta.Attachment
