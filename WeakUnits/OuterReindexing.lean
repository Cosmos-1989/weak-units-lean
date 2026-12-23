module
public import WeakUnits.InnerClosed
public import WeakUnits.PushoutReplacement

@[expose] public section

/-!
# A strict, natural outer completion map on rectangular diagrams

The counit for a right extension points towards the input. Pushing the
theta completion unit along it and taking an injective replacement gives
a natural map in the desired direction, without choosing an inverse.
-/

namespace WeakUnits.Theta
open Site
open Pasting (Arrow Simp Map simplex KanObject HEquiv SimpIso)
variable {C : Cat} {X Y Z : Pre C} {n m k : Nat}
namespace Positive
open Strings Collapse.Wreath

namespace Rect
noncomputable section
namespace Multi
open Prolong (lattice rowAt rowMap Segal row_injective)
open Prolong.Full (rows Layer Regular AxisComplete sample sampleModel recover)
open Prolong.Full.InnerIndex (descend rise lane laneMap)
open Row (fibrantModel replace replace_equiv replace_fibrant replace_iff fibrantMap)
open Outer (CompleteSegal)
variable {U V W : Pre (product n)} {R S T : Pre (product (n+1))}

namespace OuterStep
open SmallObject (Pushout Mono)

abbrev result (R : Pre (product (n+1))) := Realization.Completion.obj (raw R)

abbrev grow (R : Pre (product (n+1))) : Transform (multi (raw R)) (multi (result R)) :=
  (Realization.Completion.unit (raw R)).pull (rho (n+1)).toFun

abbrev growMap (p : Transform R S) : Transform (multi (result R)) (multi (result S)) :=
  (Realization.Completion.map (along p)).pull (rho (n+1)).toFun

theorem along_square (p : Transform R S) :
    (grow R).thenMap (growMap p) = ((along p).pull (rho (n+1)).toFun).thenMap (grow S) :=
  congrArg (fun f => Transform.pull f (rho (n+1)).toFun) (Realization.Completion.natural (along p))

open SmallObject.Cobase (pushout)

abbrev bridge (R : Pre (product (n+1))) := SmallObject.Cobase.obj (grow R) (comparison R)

def across (p : Transform R S) : Transform (bridge R) (bridge S) :=
  SmallObject.Cobase.change ((along p).pull (rho (n+1)).toFun) (growMap p) p
    (along_square p) (square p)

theorem across_id (R : Pre (product (n+1))) : across (Transform.id R) = Transform.id _ := by
  apply (pushout (grow R) (comparison R)).unique
  · change (growMap (Transform.id R)).thenMap (SmallObject.Cobase.left (grow R) (comparison R)) = SmallObject.Cobase.left (grow R) (comparison R)
    unfold growMap
    rw [along_id,Realization.Completion.map_id]
    rfl
  · rfl

theorem across_seq (p : Transform R S) (q : Transform S T) :
    across (p.thenMap q) = (across p).thenMap (across q) := by
  apply (pushout (grow R) (comparison R)).unique
  · change (growMap (p.thenMap q)).thenMap (SmallObject.Cobase.left (grow T) (comparison T)) =
      ((growMap p).thenMap (growMap q)).thenMap (SmallObject.Cobase.left (grow T) (comparison T))
    unfold growMap
    rw [along_comp,Realization.Completion.map_seq]
    rfl
  · rfl

def obj (R : Pre (product (n+1))) := SmallObject.Replacement.model (bridge R)
def map (p : Transform R S) : Transform (obj R) (obj S) := SmallObject.Replacement.map (across p)
def η (R : Pre (product (n+1))) : Transform R (obj R) :=
  (SmallObject.Cobase.right (grow R) (comparison R)).thenMap (SmallObject.Replacement.unit _)

def fromResult (R : Pre (product (n+1))) : Transform (multi (result R)) (obj R) :=
  (SmallObject.Cobase.left (grow R) (comparison R)).thenMap (SmallObject.Replacement.unit _)

theorem triangle (R : Pre (product (n+1))) :
    (grow R).thenMap (fromResult R) = (comparison R).thenMap (η R) :=
  congrArg (fun p => Transform.thenMap p (SmallObject.Replacement.unit _))
    (pushout (grow R) (comparison R)).comm

theorem map_id (R : Pre (product (n+1))) :
    map (Transform.id R) = Transform.id (obj R) := by
  unfold map
  rw [across_id]
  exact Entire.Fill.map_id _ _

theorem map_comp (p : Transform R S) (q : Transform S T) :
    map (p.thenMap q) = (map p).thenMap (map q) := by
  unfold map
  rw [across_seq]
  exact Entire.Fill.map_seq _ _ _

theorem natural (p : Transform R S) : (η R).thenMap (map p) = p.thenMap (η S) :=
  congrArg (fun f => (SmallObject.Cobase.right (grow R) (comparison R)).thenMap f)
    (SmallObject.Replacement.natural (across p))

theorem from_equiv (h : InnerClosed R) (t) : HEquiv ((fromResult R).val t) :=
  SmallObject.Replacement.changed (pushout (grow R) (comparison R))
    (fun x => Realization.Completion.mono _ ((rho (n+1)).obj x)) (comparison_equiv h)
    (fun _ => object_kan (Realization.Completion.complete _).fibrant.injective _) t

theorem fold (h : InnerClosed R) : Fold (n+1) (obj R) :=
  forward (Realization.Completion.complete _) (SmallObject.Replacement.fibrant _)
    (fromResult R) (from_equiv h)

theorem stable (h : Fold (n+1) R) (t) : HEquiv ((η R).val t) := by
  have k : Layer (rise (rho n) R) := inner_layer (fun a => Multi.comparison a) h
  have w := (Realization.Completion.equivalence (raw R)).pointwise k.complete
    (Realization.Completion.complete _)
  apply HEquiv.cancel_left (comparison_equiv h.inner t)
  have e := congrArg (fun p => HEquiv (Transform.val p t)) (triangle R)
  exact e.mp ((w _).comp (from_equiv h.inner t))

end OuterStep
end Multi
end
end Rect
end Positive
end WeakUnits.Theta
