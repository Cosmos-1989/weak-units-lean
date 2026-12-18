module
public import WeakUnits.InnerSegalCompletion
public import WeakUnits.DenseSquare

@[expose] public section

/-! # Equivalences and the components of the object space after completion -/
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

open Transport (arrows left right)
open Pasting.Arc (fibre to_fibre from_fibre)
variable {A : Boundary (restrict W.step X) Z} {s t u : (arr X).obj 0}

open Unital.Mosaic.Flow.Travel (unit_test)
open Unital.Change (InnerComplete)
open Realization (Local Pointwise)
open Realization.Completion (complete map)
variable {X Y T : Pre (theta (n+1))} (f : Transform X Y)
    {a b : (ob (C := theta n) X).obj 0}

def Equivalent (X : Pre (theta (n+1))) (a b : (ob (C := theta n) X).obj 0) : Prop :=
  ∃ v, (dom X).app v = a ∧ (cod X).app v = b ∧ Invertible (ground X) v

theorem Equivalent.send (e : Equivalent X a b) :
    Equivalent Y (sends f a) (sends f b) := by
  obtain ⟨v,rfl,rfl,u⟩ := e
  exact ⟨_,Transport.left f v,Transport.right f v,Transport.invertible f _ u⟩

theorem equivalent_iff (k : CompleteSegal X) :
    Equivalent X a b ↔ (ob X).cls a = (ob X).cls b := by
  have r := Outer.regular (S := Support.thetaSystem n)
    (Boundary.good k.fibrant (site (n+1))) (Total.first k.complete)
  rw [← show Linked (closed (site (n+1)) X) a b ↔ Equivalent X a b from
    r.criterion.trans ⟨fun ⟨v,l,t,w⟩ => ⟨v,l,t,change_base _ w⟩,
      fun ⟨v,l,t,w⟩ => ⟨v,l,t,change_base _ w⟩⟩]
  refine ⟨fun h => h.components,fun h => ?_⟩
  have q : Components.Path (ob X).edges a b := Quotient.exact h
  apply q.map id
  rintro _ _ ⟨v,rfl,rfl⟩
  exact ⟨v,rfl,rfl,(),rfl⟩

theorem reflect_equivalent (k : SegalFibrant (Support.thetaSystem (n+1)) X)
    (l : SegalFibrant (Support.thetaSystem (n+1)) Y) (h : FullyFaithful f)
    (e : Equivalent Y (sends f a) (sends f b)) : Equivalent X a b := by
  obtain ⟨v,i,j,p⟩ := e
  obtain ⟨u,a₁,a₂,q⟩ := lift_arrow f h i j
  have x := Boundary.good (S := (Support.thetaSystem n).wreathSystem) k (outer (theta n))
  have y := Boundary.good (S := (Support.thetaSystem n).wreathSystem) l (outer (theta n))
  exact ⟨u,a₁,a₂,reflect_inverse f (x.spinal _) (y.spinal _) h
    ((Invertible.components (A := ground Y) (y.spinal _) (y.endpoints _) q.components).mpr p)⟩

theorem completion_classes (k : SegalFibrant (Support.thetaSystem (n+1)) X)
    (c : InnerComplete X) :
    Equivalent X a b ↔ (ob _).cls (sends (Realization.Completion.unit X) a) =
      (ob _).cls (sends (Realization.Completion.unit X) b) :=
  Iff.trans ⟨Equivalent.send _,reflect_equivalent _ k (complete X).fibrant (unit_test k c).2⟩
    (equivalent_iff (complete _))

end DK
end
end Outer

end Positive
end WeakUnits.Theta
