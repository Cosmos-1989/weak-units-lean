module
public import WeakUnits.RightDiagram
public import WeakUnits.SimplicialIso

@[expose] public section

/-! # Transitivity and uniqueness of diagram-level right extensions -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Index
variable {P Q R : Space W} {Y T : Space V} {z : C.Obj}



noncomputable section
open Ran

open Pasting (SimpIso HEquiv)
variable {E : Cat} {J : Wide E} {B : Pre D} {A : Pre E}

structure Represents (F : Index V W) (p : Transform (X.pull F.toFun) B) where
  lift : ∀ {T : Pre C}, Transform (T.pull F.toFun) B → Transform T X
  eval : ∀ {T : Pre C} (f : Transform (T.pull F.toFun) B),
    ((lift f).pull F.toFun).thenMap p = f
  one : ∀ {T : Pre C} {g h : Transform T X},
    (g.pull F.toFun).thenMap p = (h.pull F.toFun).thenMap p → g = h

def represented (F : Index V W) (B : Pre D) : F.Represents (F.eval B) where
  lift := fullLift (F := F)
  eval := full_lift (F := F)
  one := full_unique

namespace Represents
variable {G : Index J V} {p : Transform (X.pull F.toFun) B}
    {q : Transform (B.pull G.toFun) A} (k : F.Represents p)

def compose (l : G.Represents q) :
    (G.seq F).Represents ((p.pull G.toFun).thenMap q) where
  lift r := k.lift (l.lift r)
  eval {T} r := (congrArg (fun f => (f.pull G.toFun).thenMap q) (k.eval (l.lift r))).trans (l.eval (T := T.pull F.toFun) r)
  one h := k.one (l.one h)

def canonical (k : F.Represents p) : Transform (F.rightObj B) X := k.lift (F.eval B)

theorem canonical_left :
    (fullLift (F := F) p).thenMap k.canonical = Transform.id X := by
  apply k.one
  exact (congrArg (fun a => ((fullLift (F := F) p).pull F.toFun).thenMap a)
    (k.eval (F.eval B))).trans (full_lift (F := F) p)

theorem canonical_right :
    k.canonical.thenMap (fullLift (F := F) p) = Transform.id (F.rightObj B) := by
  apply full_unique
  exact (congrArg (fun a => (k.canonical.pull F.toFun).thenMap a)
    (full_lift (F := F) p)).trans (k.eval (F.eval B))

def iso (t) : SimpIso (X.obj t) ((F.rightObj B).obj t) where
  to := (fullLift (F := F) p).val t
  inv := k.canonical.val t
  left z := congrArg (fun g => (Transform.val g t).app z) k.canonical_left
  right z := congrArg (fun g => (Transform.val g t).app z) k.canonical_right

include k in
theorem equivalent (w : ∀ t, HEquiv (p.val t)) (t) : HEquiv ((F.eval B).val t) :=
  (congrArg (fun f => HEquiv ((Transform.val f t))) (k.eval (F.eval B))).mp
    ((HEquiv.of_iso (k.iso (F.obj t)).symm).comp (w t))

end Represents
end


end Index
end Positive
end WeakUnits.Theta
