module
public import WeakUnits.FibreGluing

@[expose] public section

/-! # The cartesian identification on the specified subobject -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}
variable {D : Sub B} {u : Map D.toSimp C} {p : Map X C} {q : Map Y B}
namespace Linking
variable (g : Linking D u p q)

def includePiece (z : Fork.Pair u p n) : Piece g n where
  base := z.fst.val
  outer := g.send.app z
  over := g.over z
  inner f _ := X.act f z.snd
  natural f j _ _ := (X.comp f j _).symm
  meet f _ := ((Fork.obj u p).act f z).meet
  agree f _ := g.send.natural f z

def includeMap : Map (Fork.obj u p) g.space :=
  ⟨fun z => g.includePiece z,fun f z =>
    Piece.ext rfl (g.send.natural _ _) (fun j _ _ => X.comp j f z.snd)⟩

def Piece.here {g : Linking D u p q} (s : Piece g n) (h : D.has s.base) : X.obj n :=
  s.inner (Arrow.ident n) ((B.ident _).symm ▸ h)

theorem Piece.at_face {g : Linking D u p q} (s : Piece g n) (f : Arrow m n) h l :
    s.inner f h = X.act f (s.here l) := s.natural f (Arrow.ident _) h _

theorem Piece.here_eq {g : Linking D u p q} {s t : Piece g n} (e : s = t) h l :
    s.here h = t.here l := by cases e; rfl

theorem Piece.here_meet {g : Linking D u p q} (s : Piece g n) (h : D.has s.base) :
    u.app ⟨s.base,h⟩ = p.app (s.here h) := by
  refine Eq.trans ?_ (s.meet (Arrow.ident n) ((B.ident _).symm ▸ h))
  exact congrArg u.app (Subtype.ext (B.ident _).symm)

theorem Piece.here_agree {g : Linking D u p q} (s : Piece g n) (h : D.has s.base) :
    g.send.app ⟨_,_,s.here_meet h⟩ = s.outer := by
  refine Eq.trans ?_ ((s.agree (Arrow.ident n) ((B.ident _).symm ▸ h)).trans (Y.ident _))
  exact congrArg g.send.app (Fork.Pair.ext (Subtype.ext (B.ident _).symm) rfl)

def retrieve : Map (Fork.obj D.incl g.projection) X where
  app z := z.snd.here (Eq.mp (congrArg D.has z.meet) z.fst.property)
  natural f z := z.snd.at_face f _ _

def original : Correspondence D.incl u p g.projection where
  send := g.includeMap
  over _ := rfl
  recover := g.retrieve
  under z := by
    refine Eq.trans ?_ (z.snd.here_meet (Eq.mp (congrArg D.has z.meet) z.fst.property))
    exact congrArg u.app (Subtype.ext z.meet)
  back z := X.ident z.snd
  forth z := by
    have h : D.has z.snd.base := Eq.mp (congrArg D.has z.meet) z.fst.property
    refine Piece.ext z.meet ?_ (fun f _ l => (z.snd.at_face f l h).symm)
    refine Eq.trans ?_ (z.snd.here_agree (Eq.mp (congrArg D.has z.meet) z.fst.property))
    exact congrArg g.send.app (Fork.Pair.ext (Subtype.ext z.meet) rfl)

end Linking
end
end WeakUnits.Pasting.Horn.Classifier
