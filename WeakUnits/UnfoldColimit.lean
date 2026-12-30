module
public import WeakUnits.LocalPairAttachment
public import WeakUnits.FreshAssignment
public import WeakUnits.SiteIso

@[expose] public section

/-! # The shape used for natural fillers is the colimit of all presentations -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace LocalPair
variable {Q : SetPre C}

def unfoldCell (B : Part P) : Site.NatMap (total B) (Unfold.obj B) where
  app := Quot.lift (fun t : Leg B _ =>
      Unfold.cls ⟨t.atShape.src,t.atShape.label,t.atShape.out,t.leg⟩) (by
    rintro _ _ ⟨u,p⟩
    exact Quot.sound (show Unfold.Face.Rel _ _ from ⟨u.val,u.property,rfl⟩))
  natural f t := Quot.inductionOn t fun _ => rfl

def foldCell (B : Part P) : Site.NatMap (Unfold.obj B) (total B) where
  app := Quot.lift (fun t : Unfold.Face B _ =>
      inject ⟨t.shape,t.sectionAt,t.out⟩ t.leg) (by
    intro s t e
    obtain ⟨u,m,l⟩ := e
    exact (relation (i := ⟨s.shape,s.sectionAt,s.out⟩) (j := ⟨t.shape,t.sectionAt,t.out⟩)
      ⟨u,m⟩ s.leg).trans (congrArg (inject _) l))
  natural f t := Quot.inductionOn t fun _ => rfl

def shapeIso (B : Part P) : SetIso (total B) (Unfold.obj B) :=
  ⟨unfoldCell B,foldCell B,fun s => Quot.inductionOn s fun _ => rfl,
    fun s => Quot.inductionOn s fun _ => rfl⟩

theorem projection (B : Part P) :
    (shapeIso B).to.seq (Unfold.forget B) = evaluate B :=
  Site.NatMap.ext fun s => Quot.inductionOn s fun _ => rfl

theorem rim_iff (t : (total B).obj x) :
    (Unfold.rim B).has ((shapeIso B).to.app t) ↔ (rim B).has t :=
  Quot.inductionOn t fun _ => Iff.rfl

def boundaryIso (B : Part P) : SetIso (rim B).asPre (Unfold.rim B).asPre where
  to := ⟨fun t => ⟨(shapeIso B).to.app t.val,(rim_iff _).mpr t.property⟩,
    fun u _ => Subtype.ext ((shapeIso B).to.natural u _)⟩
  inv := ⟨fun t => ⟨(shapeIso B).inv.app t.val,(rim_iff _).mp
    ((congrArg (Unfold.rim B).has ((shapeIso B).right t.val)).mpr t.property)⟩,
    fun u _ => Subtype.ext ((shapeIso B).inv.natural u _)⟩
  left t := Subtype.ext ((shapeIso B).left t.val)
  right t := Subtype.ext ((shapeIso B).right t.val)

theorem attached_iso (B : Part P) :
    (boundaryIso B).to.seq (Unfold.rim B).embed = (rim B).embed.seq (shapeIso B).to := rfl

end LocalPair

end WeakUnits.Theta.Attachment
