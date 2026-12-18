module
public import WeakUnits.LabeledComparison

@[expose] public section

/-! # Pullback over a common discrete family of objects detects full faithfulness -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

namespace Outer
noncomputable section
open Pasting (KanFibration KanObject TrivialFibration)
open Pasting.Arc (Still Rel atEnd)
open Boundary
variable {X : Pre (wreath C)} {Z : Simp} {A : Boundary (restrict W.step X) Z}

namespace DK
open Action (hom atPair pairFor pair_iff)
open Pasting (HEquiv SimpIso Homotopy Homotopic)
open Unital (outer)
open Unital.Repetition (ground)
variable {X Y T : Pre (wreath C)} (f : Transform X Y) {S : Support C}
    {a b c : (ob X).obj 0}

open Unital.Change (chosen obj forget atV Labels)
open Pasting.Over.Fields (Record)
open Pasting.Families (pi sum)
variable {I : Type} (α : I → (ob X).obj 0) {R : Shape C}

open Pasting.Families (kan equiv add_equiv)

theorem hom_kan (k : SegalFibrant S.wreathSystem X) (a b : (ob X).obj 0) (x : C.Obj) :
    KanObject ((hom X a b).obj x) :=
  object_kan (Action.injective (a := a) (b := b) (over_closed k.injective (outer C))
    (Boundary.good k (outer C)) rfl) x

theorem row_equiv (k : SegalFibrant S.wreathSystem X) (l : SegalFibrant S.wreathSystem Y)
    (d : FullyFaithful f) (R : Shape C) : HEquiv (rowMap f α R) :=
  add_equiv (fun _ => equiv (fun _ => d _ _ _)
    (fun _ => hom_kan k _ _ _) (fun _ => hom_kan l _ _ _))
    (fun _ => kan (fun _ => hom_kan k _ _ _)) (fun _ => kan (fun _ => hom_kan l _ _ _))

theorem change_equiv (k : SegalFibrant S.wreathSystem X) (l : SegalFibrant S.wreathSystem Y)
    (d : FullyFaithful f) (R : Shape C) : HEquiv ((change f α).val R) := by
  apply HEquiv.cancel_right (HEquiv.of_trivial (decompose_trivial (sends f ∘ α) l R))
  rw [natural]
  exact (HEquiv.of_trivial (decompose_trivial α k R)).comp (row_equiv f α k l d R)

theorem change_square : (change f α).thenMap (forget (chosen (X := Y) (sends f ∘ α))) =
    (forget (chosen (X := X) α)).thenMap f := rfl
end DK
end
end Outer

end Positive
end WeakUnits.Theta
