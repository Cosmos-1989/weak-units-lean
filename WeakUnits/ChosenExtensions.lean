module
public import WeakUnits.InjectiveFill

@[expose] public section

/-! # Strict naturality of chosen fillers after injective replacement -/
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

namespace Fill
variable {I : Type} (J : I → Test C)

open Resolution (resolve coherentDiagram forwardMap backwardMap)

theorem post_backward (g : Transform (resolve Z) (raw J X)) (a : Transform X Y) :
    backwardMap (g.thenMap (SmallObject.map (tests J) a)) =
      (backwardMap g).thenMap (map J a) := rfl

theorem post_forward (p : Transform Z (obj J X)) (a : Transform X Y) :
    forwardMap (p.thenMap (map J a)) =
      (forwardMap p).thenMap (SmallObject.map (tests J) a) := by
  refine Eq.trans ?_ (Resolution.reverse _)
  exact congrArg forwardMap (congrArg (fun s => s.thenMap (map J a)) (Resolution.roundtrip p).symm)

def choose (i : I) (p : Transform (J i).src (obj J X)) :
    Transform (J i).dst (obj J X) :=
  backwardMap (SmallObject.extend (J := tests J) (i := .inl i) (forwardMap p))

theorem restrict_choice (i : I) (p : Transform (J i).src (obj J X)) :
    (J i).inc.thenMap (choose J i p) = p := by
  unfold choose
  refine (Resolution.natural _ _).symm.trans ?_
  have d := Raw.restrict_cell (Raw.valid (J := tests J) (i := .inl i) (forwardMap p))
  exact (congrArg backwardMap d).trans (Resolution.roundtrip p)

theorem preserved (a : Transform X Y) (i : I) (p : Transform (J i).src (obj J X)) :
    (choose J i p).thenMap (map J a) = choose J i (p.thenMap (map J a)) := by
  unfold choose
  exact congrArg backwardMap ((SmallObject.preserve (J := tests J) (i := .inl i) a (forwardMap p)).trans
    (congrArg (SmallObject.extend (J := tests J) (i := .inl i)) (post_forward J p a).symm))

end Fill

end
end Entire
end Positive
end WeakUnits.Theta
