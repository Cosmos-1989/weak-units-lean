module
public import WeakUnits.TransportGraph
public import WeakUnits.FiltrationPaths

@[expose] public section

/-! # A square over an edge with a specified left path -/
namespace WeakUnits.Pasting.Arc
open Cylinder (const)
open Track
variable {X Y Z : Simp} {p : Map X Y} {q : Map Y Z} {a b c d : X.obj 0}
  {u v l r : X.obj 1} {g h s t : Y.obj 1} {i j : Fin 2} {n : Nat}

abbrev Panel (X : Simp) := PartialMap (line (full (simplex 1))) X

def turn (F : Panel X) : Panel X :=
  ⟨fun z _ => F.val (z.2,z.1) trivial,fun f z _ => F.natural f (z.2,z.1) trivial⟩

structure Frame (u v l r : X.obj 1) where
  panel : Panel X
  initial : Track.along (turn panel) 0 = across u
  final : Track.along (turn panel) 1 = across v
  left : Track.along panel 0 = across l
  right : Track.along panel 1 = across r

theorem at_bars (a : atEnd u i = atEnd l 0) (b : atEnd v i = atEnd l 1) :
    Track.along (bars u v) i = (across l).restr inc := by
  apply PartialMap.ext
  rintro n t (e|e)
  · subst t
    exact (pull_end u i n).symm.trans ((congrArg (fun x => X.constant x n) a).trans (pull_end l 0 n))
  subst t
  exact (pull_end v i n).symm.trans ((congrArg (fun x => X.constant x n) b).trans (pull_end l 1 n))

theorem bars_over (F : Panel Y) (a : Track.along (turn F) 0 = across (p.app u))
    (b : Track.along (turn F) 1 = across (p.app v)) :
    (bars u v).post p = F.restr (mono inc) := by
  apply PartialMap.ext
  rintro n ⟨x,y⟩ (e|e)
  · change x = const 0 n at e
    subst x
    exact (p.natural y u).trans (val_eq a y trivial).symm
  change x = const 1 n at e
  subst x
  exact (p.natural y v).trans (val_eq b y trivial).symm

theorem edge_corners (F : Panel X) (h : F.restr (mono inc) = bars u v) (i : Fin 2) :
    atEnd (read (Track.along F i)) 0 = atEnd u i ∧
    atEnd (read (Track.along F i)) 1 = atEnd v i :=
  ⟨(F.natural (const 0 0) (Arrow.ident 1,const i 1) trivial).symm.trans
      (val_eq h (const 0 0,const i 0) (.inl rfl)),
    (F.natural (const 1 0) (Arrow.ident 1,const i 1) trivial).symm.trans
      (val_eq h (const 1 0,const i 0) (.inr rfl))⟩

theorem fill_frame (k : KanFibration p) (h : p.app u = p.app v)
    (a : atEnd l 0 = atEnd u 0) (b : atEnd l 1 = atEnd v 0) (s : Still p l) :
    ∃ r, atEnd r 0 = atEnd u 1 ∧ atEnd r 1 = atEnd v 1 ∧ Still p r ∧
      Nonempty (Frame u v l r) := by
  have start : (across l).post p = Track.along (constantSide (p.app u)) 0 := by
    apply PartialMap.ext
    intro n t _
    have e := (congrArg p.app a).trans (natural p u 0)
    exact (p.natural t l).trans ((congrArg (Y.act t) (s.atEnd 0)).trans
      ((Y.constant_natural _ t).trans ((congrArg (fun x => Y.constant x _) e).trans
        (pull_end _ 0 n))))
  obtain ⟨F,d,f,m⟩ := Track.lift k inc 0 _ _ _ (at_bars a.symm b.symm)
    (bars_over (constantSide (p.app u)) rfl (congrArg (@across Y) h)) start
  have c := edge_corners F d 1
  exact ⟨_,c.1,c.2,⟨_,(val_eq m (Arrow.ident 1,const 1 1) trivial).trans
    (pull_end (p.app u) 1 1).symm⟩,
    ⟨⟨F,PartialMap.ext fun y _ => val_eq d (const 0 _,y) (.inl rfl),
      PartialMap.ext fun y _ => val_eq d (const 1 _,y) (.inr rfl),f,
      (Theta.Site.PathRestriction.recover _).symm⟩⟩⟩

end WeakUnits.Pasting.Arc
