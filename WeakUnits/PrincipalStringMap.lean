module
public import WeakUnits.BoundaryTensorPushout

@[expose] public section

/-! # The map from the relative tensor of the globe with the punctured nerve -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
namespace Stage
open Replacements (principal includePrevious intoPartial)
variable (S : Stage B)

abbrev sphere := cut B S.globe.label
abbrev disk := (yo (C := C) S.globe.src).const
abbrev tube := BoundaryTensor.obj S.sphere (nerve S.punctured)
abbrev TubeCell := BoundaryTensor.Cell S.sphere (nerve S.punctured)

def around (f : C.hom x S.globe.src) (p : Bar.String S.punctured n) :
    Bar.String (factors S.domain (P.res f S.globe.label)) n :=
  (presentations S.domain _).lift p ⟨C.mul f (S.leg p.first),
    (P.comp _ _ _).symm.trans (congrArg (P.res f) (S.value p.first))⟩

theorem first_around (f : C.hom x S.globe.src) (p : Bar.String S.punctured n) :
    (S.around f p).first.2.val = C.mul f (S.leg p.first) :=
  congrArg Subtype.val ((presentations S.domain _).first p ⟨C.mul f (S.leg p.first),
    (P.comp _ _ _).symm.trans (congrArg (P.res f) (S.value p.first))⟩)

def encode (s : S.TubeCell x n) : Replacements.Principal B S.domain x n :=
  ⟨⟨P.res s.label S.globe.label,fun h => S.around s.label (s.parameter h)⟩,
    .inr ⟨s.label,rfl⟩⟩

theorem encode_act (u : Arrow m n) (s : S.TubeCell x n) :
    S.encode ((S.tube.obj x).act u s) = ((principal B S.domain).obj x).act u (S.encode s) := by
  apply Subtype.ext
  refine RelativeEntry.ext rfl (fun _ _ => rfl) ?_
  intro h i
  let p : Bar.String S.punctured n := s.parameter i
  exact heq_of_eq ((S.first_around s.label (p.res u)).trans
    ((congrArg (C.mul s.label) (S.natural (p.front u))).symm.trans
      (C.assoc s.label (S.leg p.first) (p.front u).val).symm))

theorem encode_pull (f : C.hom x y) (s : S.TubeCell y n) :
    S.encode ((S.tube.act f).app s) = ((principal B S.domain).act f).app (S.encode s) := by
  apply Subtype.ext
  refine RelativeEntry.ext (P.comp f s.label S.globe.label).symm (fun _ _ => rfl) ?_
  intro h i
  let p : Bar.String S.punctured n := s.parameter (old_before f (D := B) (s := P.res s.label S.globe.label) i)
  exact heq_of_eq ((S.first_around (C.mul f s.label) p).trans
    ((C.assoc f s.label (S.leg p.first)).trans
      (congrArg (C.mul f) (S.first_around s.label p)).symm))

def tubeMap : Transform S.tube (principal B S.domain) :=
  ⟨fun _ => ⟨S.encode,S.encode_act⟩,S.encode_pull⟩

end Stage

end WeakUnits.Theta.Attachment
