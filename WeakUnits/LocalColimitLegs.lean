module
public import WeakUnits.LocalPresentationDescent

@[expose] public section

/-! # The two ordinary cocones and the inclusion between their vertices -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace LocalPair
variable {Q : SetPre C}

def fromShape (i : Fresh B) : Site.NatMap (yo i.src) (total B) :=
  ⟨inject i,fun _ _ => rfl⟩

def fromPart (D : Part P) (i : Fresh B) :
    Site.NatMap (cut D i.label).asPre (over B D).asPre :=
  ⟨fun q => ⟨inject i q.val,q.property⟩,fun _ _ => rfl⟩

def transition {i j : (index B).Obj} (u : (index B).Hom i j) :
    Site.NatMap (yo i.src) (yo j.src) :=
  ⟨fun p => C.mul p u.val,fun f p => C.assoc f p u.val⟩

def partMap (D : Part P) {i j : (index B).Obj} (u : (index B).Hom i j) :
    Site.NatMap (cut D i.label).asPre (cut D j.label).asPre :=
  ⟨fun p => ⟨C.mul p.val u.val,along u p.val p.property⟩,
    fun f p => Subtype.ext (C.assoc f p.val u.val)⟩

theorem legs {i j : (index B).Obj} (u : (index B).Hom i j) :
    (transition u).seq (fromShape j) = fromShape i :=
  Site.NatMap.ext fun f => (relation u f).symm

theorem sublegs (D : Part P) {i j : (index B).Obj} (u : (index B).Hom i j) :
    (partMap D u).seq (fromPart D j) = fromPart D i :=
  Site.NatMap.ext fun f => Subtype.ext (relation u f.val).symm

theorem commutes (D : Part P) (i : Fresh B) :
    (cut D i.label).embed.seq (fromShape i) = (fromPart D i).seq (over B D).embed := rfl

theorem mono (B D : Part P) : ∀ x, Function.Injective (@(over B D).embed.app x) :=
  fun _ _ _ h => Subtype.ext h

theorem covers (t : (over B D).asPre.obj x) :
    ∃ (i : Fresh B) (f : (cut D i.label).asPre.obj x), (fromPart D i).app f = t := by
  rcases t with ⟨t,h⟩
  change Cells B x at t
  revert h
  exact Quot.inductionOn t fun p u => ⟨p.atShape,⟨p.leg,u⟩,rfl⟩

end LocalPair

end WeakUnits.Theta.Attachment
