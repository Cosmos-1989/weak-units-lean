module
public import WeakUnits.RelativeProblem

@[expose] public section

/-! # The actual diagram of spaces of extensions on the new shapes -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

open Pasting.Fillers (inc Acyclic)
namespace Problem
variable (d : Problem B T U)

variable {s : P.obj x} {t : P.obj y}

def along (f : C.hom x y) (e : P.res f t = s) : Map (d.atSection t) (d.atSection s) where
  app a := ⟨a.val.thenMap (T.act f),by
    intro m u v
    constructor
    · intro h
      exact (congrArg (T.act f).app (read_given a u v h)).trans
        (((d.given.val u h).natural f t trivial).symm.trans
          ((d.given.val u h).congr trivial trivial e))
    apply Label.ext
    intro z g h
    have w : P.res (C.mul g f) t = P.res g s :=
      (P.comp g f t).symm.trans (congrArg (P.res g) e)
    have l : B.has (P.res (C.mul g f) t) := (congrArg B.has w).mpr h
    exact (T.comp g f _).trans ((read_old a u v _ l).trans
      ((d.base.val u trivial).congr _ _ w))⟩
  natural _ _ := rfl

def diagram (D : Part P) : Diagram (index D) where
  obj i := d.atSection i.label
  res f := d.along f.val f.property
  unit _ := Subtype.ext (Map.ext fun _ => T.ident _)
  comp f g _ := Subtype.ext (Map.ext fun _ => T.comp f.val g.val _)

theorem pull_read (f : C.hom x y) (e : P.res f t = s) (a : (d.atSection t).obj n)
    (u : K.obj m) (v : Arrow m n) :
    read ((d.along f e).app a) u v = (T.act f).app (read a u v) := rfl

def localize (s : P.obj x) : Map d.solutions (d.atSection s) where
  app a :=
    ⟨{ app := fun z => (a.val.app z).val s trivial
       natural := fun u z => Label.at_eq (a.val.natural u z) s trivial },
      fun u v => ⟨fun h => Label.at_eq ((a.property u v).1 h) s trivial,
        Label.ext fun f h => ((a.val.app (u,v)).natural f s trivial).symm.trans
          (Label.at_eq (a.property u v).2 _ h)⟩⟩
  natural _ _ := rfl

theorem localize_natural (f : C.hom x y) (e : P.res f t = s) (a : d.solutions.obj n) :
    (d.along f e).app ((d.localize t).app a) = (d.localize s).app a := by
  apply Subtype.ext
  apply Map.ext
  intro m z
  exact ((a.val.app z).natural f t trivial).symm.trans ((a.val.app z).congr trivial trivial e)

end Problem

end WeakUnits.Theta.Attachment
