module
public import WeakUnits.FrameLifting

@[expose] public section

/-! # The small family of generating core inclusions and their parameter boundaries -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Entire
noncomputable section
open SmallObject

namespace Core
variable {D : SetPre C} {A B : Part D}

def partMap (h : Below A B) : Transform A.asPre.const B.asPre.const :=
  ⟨fun _ => ⟨fun t => ⟨t.val,h _ t.property⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩

theorem mono (h : Below A B) : Mono (partMap h) :=
  fun _ _ _ _ e => Subtype.ext (congrArg (fun t => t.val) e)

def labels (A : Part D) (T : Pre C) : Pasting.SimpIso (A.asPre.const.maps T) (mapping A T) where
  to :=
    { app := fun r =>
        { val := fun t h => ⟨fun u _ => (r.val _).app (⟨t,h⟩,u),
            fun v u _ => (r.val _).natural v (⟨t,h⟩,u)⟩
          natural := fun f t h => Pasting.PartialMap.ext fun u _ => r.natural f (⟨t,h⟩,u) }
      natural := fun _ _ => rfl }
  inv :=
    { app := fun q =>
        { val := fun _ => ⟨fun t => (q.val _ t.1.property).val t.2 trivial,
            fun u t => (q.val _ t.1.property).natural u t.2 trivial⟩
          natural := fun f t => Pasting.val_eq (q.natural f t.1.val t.1.property) t.2 trivial }
      natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

theorem restrict_iff (h : Below A B) :
    TrivialFibration ((partMap h).into T) ↔ TrivialFibration (restrictMap T h) :=
  ⟨fun k => Pasting.TrivialFibration.seq
      (Pasting.TrivialFibration.seq (labels B T).symm.trivial k) (labels A T).trivial,
   fun k => Pasting.TrivialFibration.seq
      (Pasting.TrivialFibration.seq (labels B T).trivial k) (labels A T).symm.trivial⟩

variable (S : Support C)
def test (x : C.Obj) := Frame.generator (partMap (top (S.core x)))

theorem valid (k : SegalFibrant S T) (x n) :
    TrivialFibration ((test S x n).inc.into T) :=
  Frame.valid _ (mono _) k.injective ((restrict_iff _).mpr (k.core _)) _

theorem criterion (k : InjectiveFibrant T) (l : ∀ x n, Extends (test S x n).inc T) :
    SegalFibrant S T :=
  ⟨k,fun x => (restrict_iff _).mp (Frame.criterion _ (mono _) (l x))⟩
end Core

end
end Entire
end Positive
end WeakUnits.Theta
