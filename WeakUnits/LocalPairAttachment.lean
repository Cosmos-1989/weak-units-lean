module
public import WeakUnits.LocalPresentationComplement
public import WeakUnits.PushoutTest

@[expose] public section

/-! # Gluing the colimit pair to the old part without assuming distinct old labels -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace LocalPair
variable {Q : SetPre C}

def wall (B : Part P) : Site.NatMap (rim B).asPre B.asPre :=
  ⟨fun t => ⟨label t.val,t.property⟩,fun f t => Subtype.ext ((evaluate B).natural f t.val)⟩

theorem mono_rim (B : Part P) : SmallObject.Mono (rim B).embed.const :=
  fun _ _ _ _ h => Subtype.ext h

theorem attachment (B : Part P) :
    SmallObject.Attachment (rim B).embed.const (wall B).const (evaluate B).const B.embed.const where
  comm := rfl
  mono := fun _ _ _ _ h => Subtype.ext h
  cover s := by
    by_cases h : B.has s
    · exact Or.inl ⟨⟨_,h⟩,rfl⟩
    exact Or.inr ⟨name s h,label_name s h⟩
  boundary t s e := ⟨⟨t,(congrArg B.has e).mpr s.property⟩,rfl⟩
  separate t u e h := separates (fun v => h ⟨⟨_,v⟩,rfl⟩) e

theorem pushout (B : Part P) :
    SmallObject.Pushout (rim B).embed.const (wall B).const (evaluate B).const B.embed.const :=
  (attachment B).pushout

end LocalPair

end WeakUnits.Theta.Attachment
