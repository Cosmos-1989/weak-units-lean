module
public import WeakUnits.FullFaithfulness

@[expose] public section

/-! # The Dwyer–Kan criterion for complete Θ-spaces -/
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

open Unital.Change (chosen all all_local local_cover forget)
open Realization (Local Pointwise)
variable {X Y T : Pre (theta (n+1))} (f : Transform X Y)

theorem test_local (k : SegalFibrant (Support.thetaSystem (n+1)) X)
    (l : SegalFibrant (Support.thetaSystem (n+1)) Y) (d : Test (C := theta n) f) :
    Local f := by
  let α := fun x : (ob X).obj 0 => x
  have p : Pointwise (n := n+1) (change f α) := change_equiv f α k l d.2
  have s : ∀ y : (ob Y).obj 0, (chosen (X := Y) (sends f ∘ α)).saturation.has y := by
    intro y
    obtain ⟨x,e⟩ := d.1 y
    exact Pasting.ComponentsOf.image_zero.mpr
      ⟨x,(congrArg (ob Y).cls ((ob Y).constant_zero (sends f x))).trans e⟩
  exact Local.cancel_left (all_local k)
    (p.local.comp (local_cover l _ (Pasting.discrete_kan _) s))

theorem criterion (k : CompleteSegal X) (l : CompleteSegal Y) :
    Pointwise f ↔ Test (C := theta n) f :=
  ⟨forward (C := theta n) f k.fibrant l.fibrant,
    fun d => (test_local f k.fibrant l.fibrant d).pointwise k l⟩

theorem local_iff (k : CompleteSegal X) (l : CompleteSegal Y) :
    Local f ↔ Test (C := theta n) f :=
  ⟨fun h => (criterion f k l).mp (h.pointwise k l),test_local f k.fibrant l.fibrant⟩

theorem after_completion (d : Test (C := theta n) f)
    (k : SegalFibrant (Support.thetaSystem (n+1)) X)
    (l : SegalFibrant (Support.thetaSystem (n+1)) Y) :
    Pointwise (Realization.Completion.map f) :=
  (Realization.Completion.detects _).mp (test_local f k l d)
end DK
end
end Outer

end Positive
end WeakUnits.Theta
