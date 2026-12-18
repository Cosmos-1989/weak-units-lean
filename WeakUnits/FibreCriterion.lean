module
public import WeakUnits.HomComparison
public import WeakUnits.BinaryRealization

@[expose] public section

/-! # Pointwise equivalences are essentially surjective and fully faithful on complete homs -/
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

open Pasting.Families (pi)
open Assembly (splitTwo)

def pairIso (X : Pre (wreath C)) :
    SimpIso (ground X).ends (pi (fun _ : Bool => ob X)) where
  to :=
    { app := fun t i => if i then t.right else t.left
      natural := fun u t => funext fun i => by cases i <;> rfl }
  inv := ⟨fun t => ⟨(),t false,t true,rfl,rfl⟩,fun _ _ => rfl⟩
  left _ := Boundary.Pair.ext rfl rfl
  right _ := funext fun i => by cases i <;> rfl

theorem pair_equiv (k : KanObject (ob X)) (l : KanObject (ob Y)) (w : HEquiv (points f)) :
    HEquiv (onPair f) :=
  ((HEquiv.of_iso (pairIso X)).comp
    (Pasting.Families.equiv (f := fun _ : Bool => points f)
      (fun _ => w) (fun _ => k) (fun _ => l))).comp (HEquiv.of_iso (pairIso Y).symm)

theorem forward (k : SegalFibrant S.wreathSystem X) (l : SegalFibrant S.wreathSystem Y)
    (w : ∀ i, HEquiv (f.val i)) : Test f := by
  refine ⟨fun y => (w (pt C)).onto y,fun a b x => ?_⟩
  have g := Boundary.good k (outer C)
  have d := Boundary.good l (outer C)
  have r : HEquiv (atFibre f a b x) :=
    Pasting.Over.equiv _ _ (law f x) rfl (g.endpoints x) (d.endpoints x)
      (g.tests.ends_kan (Pasting.discrete_kan _)) (d.tests.ends_kan (Pasting.discrete_kan _))
      (w _) (pair_equiv f (object_kan k.injective _) (object_kan l.injective _) (w _))
  exact ((HEquiv.of_iso (fibreIso X a b x)).comp r).comp (HEquiv.of_iso (fibreIso Y _ _ x).symm)
end DK
end
end Outer

end Positive
end WeakUnits.Theta
