module
public import WeakUnits.ExcisionStage

@[expose] public section

/-! # Identification of the filler spaces at individual labels of an excision -/
namespace WeakUnits.Theta.Attachment
open Site Ordinary Bar
open Pasting (Simp Map Arrow PartialMap Sub KanObject KanFibration HEquiv SimpIso)
variable {C : Cat} {P : SetPre C} {B D : Part P} {T : Pre C}
  {x y z : C.Obj} {m n k : Nat} {K L : Simp} {U : Sub K}
variable {Q : SetPre C} {E : Part Q}
namespace PairMap.Excision
variable {f : PairMap E B} (h : f.Excision)
variable (d : Problem B T U)

def recoverLocal (t : Q.obj x) :
    Map ((f.pull d).atSection t) (d.atSection (f.map.app t)) where
  app a := ⟨a.val,fun v u => ⟨(a.property v u).1,by
    apply Label.ext
    intro y g b
    have e := f.map.natural g t
    have r := (congrArg B.has e).mpr b
    exact (Problem.read_old a v u g (h.old _ r)).trans
      ((d.base.val v trivial).congr r b e)⟩⟩
  natural _ _ := rfl

def sectionIso (t : Q.obj x) (h : f.Excision) :
    SimpIso (d.atSection (f.map.app t)) ((f.pull d).atSection t) :=
  ⟨f.localMap d t,h.recoverLocal d t,fun _ => rfl,fun _ => rfl⟩

def adjust {p : P.obj x} (t : Q.obj x) (e : f.map.app t = p) (h : f.Excision) :
    SimpIso (d.atSection p) ((f.pull d).atSection t) := by
  subst p
  exact h.sectionIso d t

theorem adjust_value {p : P.obj x} (t : Q.obj x) (e : f.map.app t = p)
    (a : (d.atSection p).obj n) :
    ((h.adjust d t e).to.app a).val = a.val := by
  subst p
  rfl

end PairMap.Excision

end WeakUnits.Theta.Attachment
