module
public import WeakUnits.StrictRightAdjunction
public import WeakUnits.EntireDiagrams

@[expose] public section

/-! # Right extension on full diagrams and its counit -/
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
variable (F : Index V W) (A : Pre D) {B E : Pre D}

def full : Index (Wide.all D) (Wide.all C) :=
  ⟨F.toFun, fun _ => trivial⟩

def rightObj : Pre C :=
  Entire.diagram (Strict.obj F.full (Entire.whole A))

def eval : Transform ((F.rightObj A).pull F.toFun) A :=
  Entire.transform (Strict.counit F.full (Entire.whole A))

variable {F A}

def fullLift (a : Transform (X.pull F.toFun) A) : Transform X (F.rightObj A) :=
  Entire.transform (Strict.lift (F := F.full) (P := Entire.whole X) (Entire.asMor a))

theorem full_lift (a : Transform (X.pull F.toFun) A) :
    ((fullLift (F := F) a).pull F.toFun).thenMap (F.eval A) = a :=
  congrArg Entire.transform
    (Strict.right (F := F.full) (P := Entire.whole X) (Entire.asMor a))

theorem full_unique {g l : Transform X (F.rightObj A)}
    (h : (g.pull F.toFun).thenMap (F.eval A) =
      (l.pull F.toFun).thenMap (F.eval A)) : g = l :=
  congrArg Entire.transform (Strict.one (F := F.full) (Y := Entire.whole A)
    (g := Entire.asMor g) (l := Entire.asMor l) (congrArg Entire.asMor h))

theorem right_fibrant (F : Index V W) (k : InjectiveFibrant A) :
    InjectiveFibrant (F.rightObj A) :=
  Entire.to_full (Strict.fibrant F.full (Entire.injective k))

def rightMap (F : Index V W) (a : Transform A B) :
    Transform (F.rightObj A) (F.rightObj B) :=
  fullLift (F := F) ((F.eval A).thenMap a)

theorem eval_natural (F : Index V W) (a : Transform A B) :
    ((F.rightMap a).pull F.toFun).thenMap (F.eval B) = (F.eval A).thenMap a :=
  full_lift (F := F) _

theorem right_comp (F : Index V W) (a : Transform A B) (b : Transform B E) :
    F.rightMap (a.thenMap b) = (F.rightMap a).thenMap (F.rightMap b) := by
  apply full_unique
  rw [eval_natural]
  exact (congrArg (fun z => z.thenMap b) (F.eval_natural a)).symm.trans
    (congrArg (fun z => ((F.rightMap a).pull F.toFun).thenMap z) (F.eval_natural b)).symm

end


end Index
end Positive
end WeakUnits.Theta
