module
public import WeakUnits.PushInner
public import WeakUnits.LimitStrings

@[expose] public section

/-! # Pointwise computation of the right extension by coherent limits -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Rect
noncomputable section
namespace Prolong
open Unital (outer)
open Pasting (SimpIso)
open Ran (identical)
variable {s t r : C.Obj} {a b d : Nat}

namespace Full


namespace InnerIndex
open Ran
variable {Y Z : Pre (delta D)} {B E : Pre (delta C)}
variable (F : Index V W)

open Ran.Strict (address probe)
variable (Y : Pre (delta D)) (a : Nat)

open Pasting (StringDiagram)
open Bar (Diagram)
open Unital.Extension.Pin (unitStep)

abbrev diagram (x : C.Obj) := value F.full (Entire.whole (lane Y a)) x

def direction (u : Arrow b a) (x : C.Obj) :
    Diagram.NatMap (diagram F Y a x) (diagram F Y b x) :=
  ⟨fun z => (move Y u).val z.src,fun g t => (move Y u).natural g.leg t⟩

def limitMap : Transform (lane (rise F Y) a)
    (Entire.diagram (Ran.extend F.full (Entire.whole (lane Y a)))) :=
  (fetch F Y a).thenMap (Entire.transform (Strict.compare F.full _))

theorem limit_equiv (k : InjectiveFibrant Y) (x) : HEquiv ((limitMap F Y a).val x) :=
  (HEquiv.of_iso (rowIso F Y a x)).comp
    (Strict.weak (F := F.full) (Entire.injective
      (row_injective ((forms D).restrict_fibrant k) a)) x)

theorem compare_natural {A B : Pre D} (p : Transform A B) :
    (Entire.asMor (F.rightMap p)).seq (Strict.compare F.full (Entire.whole B)) =
      (Strict.compare F.full (Entire.whole A)).seq (Ran.map F.full (Entire.asMor p)) := by
  have k := Ran.unit_natural F.full (Entire.asMor (F.rightMap p))
  have e := congrArg (fun r : Transform ((F.rightObj A).pull F.toFun) B => (Ran.unit F.full (Entire.whole (F.rightObj A))).seq
    (Ran.map F.full (Entire.asMor r))) (F.eval_natural p)
  exact (congrArg (fun r => r.seq (Ran.map F.full (Entire.asMor (F.eval B)))) k.symm).trans e

theorem limit_natural (u : Arrow b a) (x : C.Obj) :
    ((limitMap F Y a).val x).thenMap (direction F Y a u x).onLimit =
      ((move (rise F Y) u).val x).thenMap ((limitMap F Y b).val x) := by
  have e := congrArg (fun r => (fetch F Y a).thenMap (Entire.transform r))
    (compare_natural F (move Y u)).symm
  have h := congrArg (fun r => r.thenMap (Entire.transform (Strict.compare F.full
    (Entire.whole (lane Y b))))) (fetch_move F Y a u).symm
  exact congrArg (fun r => r.val x) (e.trans h)

end InnerIndex

end Full

end Prolong
end
end Rect

end Positive
end WeakUnits.Theta
