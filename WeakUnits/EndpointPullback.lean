module
public import WeakUnits.BasedLoopCriterion

@[expose] public section

/-! # The path pullback and the inclusion of its fibre in explicit coordinates -/
namespace WeakUnits.Bar.Diagram.Base
open Pasting Pasting.Fillers Pasting.PathObject
variable {X Z : Simp} {m n : Nat}

/-- A path from z to f(t), with the endpoint t in the source recorded. -/
structure TrackAt (f : Map X Z) (z : Z.obj 0) (n : Nat) where
  point : X.obj n
  line : (path Z).obj n
  start : Z.constant z n = (ev Z ⟨0,by decide⟩).app line
  finish : (ev Z ⟨1,by decide⟩).app line = f.app point

variable {f : Map X Z} {z : Z.obj 0}

theorem TrackAt.ext {a b : TrackAt f z n} (e : a.point = b.point) (r : a.line = b.line) :
    a = b := by cases a; cases b; cases e; cases r; rfl

def pullPaths (f : Map X Z) (z : Z.obj 0) : Simp where
  obj := TrackAt f z
  act u t := ⟨X.act u t.point,(path Z).act u t.line,
    (Z.constant_natural z u).symm.trans ((congrArg (Z.act u) t.start).trans
      ((ev Z ⟨0,by decide⟩).natural u _).symm),
    ((ev Z ⟨1,by decide⟩).natural u _).trans ((congrArg (Z.act u) t.finish).trans
      (f.natural u _).symm)⟩
  ident _ := TrackAt.ext (X.ident _) rfl
  comp u v _ := TrackAt.ext (X.comp u v _) rfl

/-- Both endpoints of each path are constant at z. -/
abbrev closedPaths (z : Z.obj 0) := pullPaths (basepoint z) z

def includeLoops (f : Map X Z) (x : X.obj 0) :
    Map (closedPaths (f.app x)) (pullPaths f (f.app x)) where
  app t := ⟨X.constant x _,t.line,t.start,t.finish.trans (f.natural _ x).symm⟩
  natural u _ := TrackAt.ext (X.constant_natural x u).symm rfl

def pullIso (f : Map X Z) (z : Z.obj 0) : SimpIso (obstruction f z) (pullPaths f z) where
  to := ⟨fun t => ⟨t.snd,t.fst.line,t.fst.eq,t.meet⟩,fun _ _ => rfl⟩
  inv := ⟨fun t => ⟨⟨(),t.line,t.start⟩,t.point,t.finish⟩,fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

def closedIso (z : Z.obj 0) : SimpIso (between z z) (closedPaths z) where
  to := ⟨fun t => ⟨(),t.val.line,t.val.eq,t.property⟩,fun _ _ => rfl⟩
  inv := ⟨fun t => ⟨⟨(),t.line,t.start⟩,t.finish⟩,fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

end WeakUnits.Bar.Diagram.Base
