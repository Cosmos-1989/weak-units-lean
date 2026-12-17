module
public import WeakUnits.MarkedComponents

@[expose] public section

/-! # Relative lifting of a family of markings with prescribed parameter boundary -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

open Pasting.Cylinder (const)
namespace Marks
variable {B : Collapses C} (A : Marks B X)

open Pasting (PartialMap KanObject CompleteMap)
variable {U V : Pasting.Sub K}

/-- The globe tests used for a complete target. -/
structure Tests (B : Collapses C) (T : Pre C) where
  kan : ∀ i, KanObject (T.obj (B.upper i))
  complete : ∀ i, CompleteMap (T.act (B.arrow i))

namespace Data
variable {A}

def pull (D : A.Data L T) (g : Map K L) : A.Data K T where
  old := (X.vary g).thenMap D.old
  endMap a := g.thenMap (D.endMap a)
  path a := Pasting.Map.thenMap (Y := times L (simplex 1)) (X := times K (simplex 1))
    ⟨fun t => (g.app t.1,t.2),fun u t => Prod.ext (g.natural u t.1) rfl⟩ (D.path a)
  start a _ t := D.start a (g.app t)
  finish a _ t := D.finish a (g.app t)

theorem pull_read (p : Transform (A.attach.tensor L) T) (g : Map K L) :
    (read p).pull g = read ((A.attach.vary g).thenMap p) := rfl

theorem assemble_pull (D : A.Data L T) (g : Map K L) :
    (D.pull g).assemble = (A.attach.vary g).thenMap D.assemble :=
  (congrArg (fun E => (Data.pull E g).assemble) (read_assemble D).symm).trans
    (recover ((A.attach.vary g).thenMap D.assemble))

theorem extend (l : Tests B T) (u : Pasting.Below U V)
    (D : A.Data U.toSimp T) (q : Transform (X.tensor V.toSimp) T)
    (e : D.old = (X.vary u.embed).thenMap q)
    (g : ∀ (a : A.Idx) {n} (s : V.toSimp.obj n),
      (T.act (B.arrow a.1)).saturation.has ((A.marked q a).app s)) :
    ∃ E : A.Data V.toSimp T, E.pull u.embed = D ∧ E.old = q := by
  have lft (a : A.Idx) := (l.complete a.1).lift (l.kan a.1) u
    (D.path a).onTrack (D.endMap a).onSub (A.marked q a).onSub
    (Pasting.PartialMap.ext fun t h => (D.start a ⟨t,h⟩).trans
      (congrArg (fun r : Transform (X.tensor U.toSimp) T => (A.marked r a).app ⟨t,h⟩) e))
    (Pasting.PartialMap.ext fun t h => D.finish a ⟨t,h⟩) (fun t h => g a ⟨t,h⟩)
  let path := fun a => Classical.choose (lft a)
  let bot := fun a => Classical.choose (Classical.choose_spec (lft a))
  have result (a : A.Idx) := Classical.choose_spec (Classical.choose_spec (lft a))
  let E : A.Data V.toSimp T :=
    { old := q
      endMap := fun a => (bot a).asMap
      path := fun a => (path a).asTrack
      start := fun a _ t => Pasting.val_eq (result a).2.2.1 t.val t.property
      finish := fun a _ t => Pasting.val_eq (result a).2.2.2 t.val t.property }
  exact ⟨E,Data.ext e.symm
    (fun a => Pasting.Map.ext fun s => Pasting.val_eq (result a).2.1 s.val s.property)
    (fun a => Pasting.Map.ext fun t => Pasting.val_eq (result a).1 (t.1.val,t.2) t.1.property),rfl⟩

end Data
end Marks
end WeakUnits.Theta
