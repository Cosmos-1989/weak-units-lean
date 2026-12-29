module
public import WeakUnits.DegenerateObjectRows
public import WeakUnits.DiagramWeakDetection

@[expose] public section

/-! # Collapsing the entire degenerate object row by a homotopically valid pushout -/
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

def normalized (M : Bundle C) : Pre (delta C) :=
  SmallObject.Cobase.obj (zero M.space) (collapse M)

def includeSpace (M : Bundle C) : Transform M.space (normalized M) :=
  SmallObject.Cobase.left _ _

def includeObjects (M : Bundle C) :
    Transform (constant (delta C) (Bundle.objects M)) (normalized M) :=
  SmallObject.Cobase.right _ _

theorem pushout (M : Bundle C) : SmallObject.Pushout (zero M.space) (collapse M)
    (includeSpace M) (includeObjects M) :=
  SmallObject.Cobase.pushout _ _

theorem zero_eq (M : Bundle C) (x : C.Obj) :
    (includeSpace M).val (0,x) = (objectMap M x).thenMap ((includeObjects M).val (0,x)) :=
  Map.ext fun t =>
    (congrArg ((includeSpace M).val (0,x)).app (at_zero M.space x t).symm).trans
      (congrArg (fun U => (Transform.val U (0,x)).app t) (pushout M).comm)

def map (f : M.Hom N) : Transform (normalized M) (normalized N) :=
  SmallObject.Cobase.glue _ _ (f.val.thenMap (includeSpace N))
    ((constantMap (delta C) f.base).thenMap (includeObjects N)) (by
      let d := Tuple.liftMap (laneMap f.val 0)
      exact (congrArg (fun t => Transform.thenMap t (includeSpace N))
        (zero_natural f.val)).trans
          ((congrArg d.thenMap (pushout N).comm).trans
            (congrArg (fun t => Transform.thenMap t (includeObjects N))
              (collapse_natural f).symm)))

theorem map_id (M : Bundle C) : map (Family.ident M) = Transform.id _ :=
  (pushout M).unique rfl rfl

theorem map_comp {R : Bundle C} (f : M.Hom N) (g : N.Hom R) :
    map (Family.compose f g) = (map f).thenMap (map g) :=
  (pushout M).unique rfl rfl

theorem local_equivalence (s : Based M) :
    Theory.Local InjectiveFibrant (includeSpace M) :=
  fun _ k => (pushout M).change (mono _) (fun i => objects_weak s i.2) k

theorem pointwise (s : Based M) (i) : Pasting.WeakMap ((includeSpace M).val i) :=
  (ObjectKan.characterization _).mp (local_equivalence s) i

end Normalize

end
end WeakUnits.Theta.Positive.Rect.Algebra
