module
public import WeakUnits.StageObstruction

@[expose] public section

/-! # Change of labels in a relative extension problem -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv TrivialFibration)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K} {W : Sub L}

variable {Q : SetPre C} {E : Part Q}

structure PairMap (B : Part P) (E : Part Q) where
  map : Site.NatMap P Q
  carry : ∀ {x} (s : P.obj x), B.has s → E.has (map.app s)

namespace PairMap
variable (f : PairMap B E) (d : Problem E T U)

def all : PairMap (full P) (full Q) := ⟨f.map,fun _ _ => trivial⟩

def back (T : Pre C) : Map (space E T) (space B T) where
  app a :=
    { val := fun s h => a.val _ (f.carry s h)
      natural := fun u s h => (a.congr _ (E.stable u (f.carry s h)) (f.map.natural u s)).trans
        (a.natural u _ _) }
  natural _ _ := rfl

def pull : Problem B T U where
  given := d.given.post (f.all.back T)
  base := d.base.post (f.back T)
  agree := PartialMap.ext fun t h => Label.ext fun s e => d.fixed t h _ (f.carry s e)

def localMap (s : P.obj x) : Map (d.atSection (f.map.app s)) (f.pull d |>.atSection s) where
  app u := ⟨u.val,fun t w => ⟨(u.property t w).1,by
    apply Label.ext
    intro y g h
    have l := f.carry _ h
    have e := f.map.natural g s
    have r := (congrArg E.has e).mp l
    exact (Problem.read_old u t w g r).trans ((d.base.val t trivial).congr r l e.symm)⟩⟩
  natural _ _ := rfl

theorem compatible (s : P.obj x) (t : P.obj y) (g : C.hom x y) (h : P.res g t = s) :
    (d.along g ((f.map.natural g t).symm.trans (congrArg f.map.app h))).thenMap
        (f.localMap d s) =
      (f.localMap d t).thenMap ((f.pull d).along g h) := rfl

end PairMap

end WeakUnits.Theta.Attachment
