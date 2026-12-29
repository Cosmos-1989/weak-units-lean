module
public import WeakUnits.ResolvedObjectRows

@[expose] public section

/-! # Naturality of the family comparison, including the map on parameters -/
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

namespace Normalize

theorem extend_natural (f : M.Hom N) :
    (extend M).thenMap (Resolve.map (map f)) = f.val.thenMap (extend N) :=
  congrArg (includeSpace M).thenMap ((Resolve.Q C).natural (map f))

theorem points_natural (f : M.Hom N) :
    (points M).thenMap (Resolve.map (map f)) =
      (constantMap (delta C) f.base).thenMap (points N) :=
  congrArg (includeObjects M).thenMap ((Resolve.Q C).natural (map f))

theorem space_natural (f : M.Hom N) :
    Map.thenMap f.base (spaceMap N) =
      (spaceMap M).thenMap ((Resolve.map (map f)).val (0,C.pt)) :=
  congrArg (fun a => Transform.val a (0,C.pt)) (points_natural f).symm

theorem lift_natural (f : M.Hom N) :
    Family.compose f (lift N) = Family.compose (lift M)
      (Split.send (Resolve.fibrant _) (Resolve.fibrant _) (Resolve.map (map f))) := by
  apply Family.Hom.ext (space_natural f)
  apply Transform.ext
  intro i k t
  apply Pasting.Fork.Pair.ext
  · exact SmallObject.apply_eq (x := i) (extend_natural f).symm t
  · apply funext
    intro j
    exact (congrArg (spaceMap N).app
      (congrFun (congrArg (fun g => Map.app g t) (f.square i)) j)).trans
      (congrArg (fun a => Map.app a ((M.proj.val i).app t j)) (space_natural f))

theorem bridge_natural (f : M.Hom N) :
    (Resolve.map f.val).thenMap (Resolve.map (includeSpace N)) =
      (Resolve.map (includeSpace M)).thenMap (Resolve.map (map f)) :=
  ((Resolve.Q C).map_seq _ _).symm.trans ((Resolve.Q C).map_seq (includeSpace M) (map f))

theorem whole_weak {f : M.Hom N} (s : Based M) (t : Based N) (w : Family.Weak f) :
    Theory.Pointwise (Resolve.map (map f)) := by
  intro i
  apply HEquiv.cancel_left (extend_weak s i)
  exact (congrArg HEquiv (congrArg (fun a => Transform.val a i) (extend_natural f))).mpr
    ((((tested_total f).mp w).2 i).comp (extend_weak t i))

end Normalize

end
end WeakUnits.Theta.Positive.Rect.Algebra
