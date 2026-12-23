module
public import WeakUnits.TrackSquare

@[expose] public section

/-! # Lifting a change of generators by filling the comparison square -/
namespace WeakUnits.Pasting.Arc
open Cylinder (const)
open Track
variable {X Y Z : Simp} {p : Map X Y} {q : Map Y Z} {a b c d : X.obj 0}
  {u v l r : X.obj 1} {g h s t : Y.obj 1} {i j : Fin 2} {n : Nat}

theorem Frame.lift (F : Frame g h s t) (k : KanFibration p)
    (l : Joins p s a c) (r : Joins p t b d) (e : Joins p h c d) :
    Joins p g a b := by
  obtain ⟨u,ua,uc,us⟩ := l
  obtain ⟨v,vb,vd,vt⟩ := r
  obtain ⟨w,wc,wd,wh⟩ := e
  have i := at_bars (uc.trans wc.symm) (vd.trans wd.symm)
  have j := bars_over (p := p) (u := u) (v := v) (turn F.panel)
    (F.left.trans (congrArg (@across Y) us.symm))
    (F.right.trans (congrArg (@across Y) vt.symm))
  have start := (Theta.Indexed.image p w).trans
    ((congrArg (@across Y) wh).trans F.final.symm)
  obtain ⟨B,m,_,n⟩ := Track.lift k inc 1 _ _ _ i j start
  have c := edge_corners B m 0
  exact ⟨_,c.1.trans ua,c.2.trans vb,read_over
    ((congrArg (fun z => Track.along z 0) n).trans F.initial)⟩

/-- The path chosen on the right need not be prescribed in advance.
    It suffices to realize all relative classes on that side. -/
def Realizes (p : Map X Y) (q : Map Y Z) (a b : X.obj 0) :=
  ∀ w, atEnd w (Fin.castSucc (Fin.last 0)) = p.app a →
    atEnd w (Fin.last 1) = p.app b → Still q w → Joins p w a b

theorem change_generators (k : KanFibration p) (m : KanFibration q)
    (e : p.app a = atEnd g 0) (f : p.app b = atEnd g 1)
    (same : q.app g = q.app h) (l : Rel q (p.app a) (p.app c))
    (left : Realizes p q a c) (right : Realizes p q b d) (new : Joins p h c d) :
    Joins p g a b := by
  obtain ⟨w,u,v,s⟩ := l.compress m
  obtain ⟨r,x,y,z,⟨H⟩⟩ := fill_frame m same (u.trans e) (v.trans new.left) s
  exact H.lift k (left _ u v s) (right r (x.trans f.symm) (y.trans new.right.symm) z) new

end WeakUnits.Pasting.Arc
