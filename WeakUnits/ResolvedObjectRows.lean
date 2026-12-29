module
public import WeakUnits.LiftToSplitRows

@[expose] public section

/-! # Injective replacements before and after collapsing degenerate rows -/
namespace WeakUnits.Theta.Positive.Rect.Algebra
open Pasting (Arrow Simp Map HEquiv KanObject KanFibration SimpIso)
open Ordinary (Relative RelFun LocalizedInverses)
open Bisimplex.Total.Families
noncomputable section
variable {C : Cat} {m n p k l : Nat} {x y t : C.Obj} {S T : Simp}

variable {M N : Bundle C} {A B : Diagram C}
open Prolong
open Prolong.Full (rows)
open Pasting (TrivialFibration)
variable {X Y Z : Pre (delta C)}
open Prolong.Full.InnerIndex (lane laneMap)

namespace Resolve

abbrev Q (C : Cat) := Theory.basic (delta C)
abbrev obj (X : Pre (delta C)) := (Q C).obj X
abbrev map (f : Transform X Y) := (Q C).map f
abbrev unit (X : Pre (delta C)) := (Q C).unit X

theorem fibrant (X : Pre (delta C)) : InjectiveFibrant (obj X) := (Q C).model X

theorem strong (X : Pre (delta C)) (k : ∀ i, KanObject (X.obj i)) :
    Theory.Pointwise (unit X) :=
  fun i => Pasting.KanTest.detect ((Pasting.weakMap_iff _).mp (ObjectKan.weak_unit X i))
    (k i) (Site.object_kan (fibrant X) i)

theorem preserves {f : Transform X Y} (h : Theory.Pointwise f) :
    Theory.Pointwise (map f) :=
  ((Q C).detects _).mp ((Q C).of_pointwise h)

theorem reduced (h : Globular X) (k : ∀ i, KanObject (X.obj i)) : Reduced (obj X) :=
  ⟨fibrant X,(globular_iff (unit X) (strong X k)).mp h⟩

theorem from_based (s : Based M) : Reduced (obj M.space) :=
  reduced (based_globular s) (total_kan M)

end Resolve

namespace Normalize

def whole (M : Bundle C) := Resolve.obj (normalized M)
def extend (M : Bundle C) := (includeSpace M).thenMap (Resolve.unit (normalized M))
def points (M : Bundle C) := (includeObjects M).thenMap (Resolve.unit (normalized M))

def spaceMap (M : Bundle C) :
    Map (Bundle.objects M) (Split.centre (whole M)) := (points M).val (0,C.pt)

theorem factors (M : Bundle C) : Split.Factors (extend M) (spaceMap M) := by
  intro x
  apply Map.ext
  intro k t
  exact (congrArg ((Resolve.unit (normalized M)).val (0,x)).app
    (congrArg (fun g => Map.app g t) (zero_eq M x))).trans
    ((points M).natural (x := (0,x)) (y := (0,C.pt))
      (Arrow.ident 0,C.last x) ((objectMap M x).app t))

theorem extend_weak (s : Based M) : Theory.Pointwise (extend M) := by
  intro i
  apply Pasting.KanTest.detect _ (total_kan M i) (Site.object_kan (Resolve.fibrant _) i)
  exact Pasting.KanTest.comp ((Pasting.weakMap_iff _).mp (pointwise s i))
    ((Pasting.weakMap_iff _).mp (ObjectKan.weak_unit (normalized M) i))

theorem whole_reduced (s : Based M) : Reduced (whole M) :=
  ⟨Resolve.fibrant _,(globular_iff (extend M) (extend_weak s)).mp (based_globular s)⟩

def lift (M : Bundle C) := Split.lift (extend M) (spaceMap M) (Resolve.fibrant _) (factors M)

theorem lift_weak (s : Based M) : Family.Weak (lift M) :=
  Split.lift_weak _ _ s (whole_reduced s) (factors M) (extend_weak s)

theorem bridge (s : Based M) : Theory.Pointwise (Resolve.map (includeSpace M)) :=
  ((Resolve.Q C).detects _).mp (local_equivalence s)

end Normalize

end
end WeakUnits.Theta.Positive.Rect.Algebra
