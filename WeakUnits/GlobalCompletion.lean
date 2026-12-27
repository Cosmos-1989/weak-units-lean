module
public import WeakUnits.GridGenerators
public import WeakUnits.PresentedLocalization
public import WeakUnits.TamMappingTests

@[expose] public section

/-! # The recursive and global reflections agree on their common domain -/

namespace WeakUnits.Tamsamani.Coordinates.Completion
open Theta (Cat Pre Transform InjectiveFibrant)
open Theta.Positive (Theory)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Multi (Fold TopHoms truncated truncated_iff)
open Theta.Positive.Rect.Multi.Presentation (folded top)
open Pasting (HEquiv TrivialFibration)
noncomputable section
variable {n : Nat} {U V W : Pre (grid n)}

theorem local_all (a : Transform U V) : Theory.Local (Fold n) a ↔ Local a :=
  ⟨fun k {_} => k _,fun k _ => k⟩

theorem global_test (a : Transform U V) :
    Local a ↔ Theory.Pointwise ((folded n).map a) :=
  (local_all a).symm.trans ((folded n).detects a)

theorem global_top (a : Transform U V) (h : Local a) :
    Theory.Pointwise ((top n).map a) :=
  ((top n).detects a).mp fun _ k => h k.1

theorem both_tests (k : Admissible (view U)) (l : Admissible (view V))
    (a : Transform U V) : Theory.Local (truncated n).member a ↔ Local a := by
  refine ⟨fun h => ?_,fun h _ t => h t.1⟩
  apply (detection k.fold l.fold a).mpr
  apply ((top n).local_iff k.member l.member).mp
  intro T e
  apply HEquiv.cancel_right (into_local U e.1)
  have t := congrArg (fun q => q.into T) (into_natural a)
  change HEquiv (((into U).thenMap (applyMap a)).into T)
  exact Eq.mp (congrArg HEquiv t) ((into_local V e.1).comp (h T e))

/-- Both global functors detect precisely the weak maps in the
set-valued Tamsamani category. -/
theorem discrete_global (k : Recursive.Essential.T (view U)) (l : Recursive.Essential.T (view V))
    (a : Transform U V) :
    Recursive.Essential.DK (readMap a) ↔ Theory.Pointwise ((folded n).map a) :=
  (discrete_mapping_test k l a).symm.trans (global_test a)

theorem discrete_top (k : Recursive.Essential.T (view U)) (l : Recursive.Essential.T (view V))
    (a : Transform U V) :
    Recursive.Essential.DK (readMap a) ↔ Theory.Pointwise ((top n).map a) :=
  (discrete_mapping_test k l a).symm.trans
    ((both_tests (of_discrete k) (of_discrete l) a).symm.trans ((top n).detects a))

theorem comparison_left (U : Pre (grid n)) : Theory.Pointwise ((folded n).map (into U)) :=
  (global_test _).mp (into_local U)

theorem comparison_right (k : Fold n (completed U)) :
    Theory.Pointwise ((folded n).unit (completed U)) := (folded n).on_model k

theorem comparison_square (a : Transform U V) :
    ((folded n).map (into U)).thenMap ((folded n).map (applyMap a)) =
      ((folded n).map a).thenMap ((folded n).map (into V)) :=
  ((folded n).map_seq _ _).symm.trans
    ((congrArg (folded n).map (into_natural a).symm).trans ((folded n).map_seq _ _))

theorem top_left (U : Pre (grid n)) : Theory.Pointwise ((top n).map (into U)) :=
  global_top _ (into_local U)

theorem top_right (k : Admissible (view U)) :
    Theory.Pointwise ((top n).unit (completed U)) := (top n).on_model k.member

theorem top_square (a : Transform U V) :
    ((top n).map (into U)).thenMap ((top n).map (applyMap a)) =
      ((top n).map a).thenMap ((top n).map (into V)) :=
  ((top n).map_seq _ _).symm.trans
    ((congrArg (top n).map (into_natural a).symm).trans ((top n).map_seq _ _))

theorem global_truncated (k : Admissible (view U)) :
    (truncated n).member ((folded n).obj U) := by
  have h := (folded n).model U
  have l := (folded n).of_pointwise (comparison_left U)
  obtain ⟨b,s,t⟩ := l.inverse h ((folded n).model _)
  have w : Theory.Pointwise b := fun x =>
    ⟨((folded n).map (into U)).val x,Theta.Positive.Row.at_entry t x,Theta.Positive.Row.at_entry s x⟩
  exact (truncated n).forward_closed k.member h.injective
    (((folded n).unit (completed U)).thenMap b)
    (fun x => (comparison_right k.fold x).comp (w x))

end
end WeakUnits.Tamsamani.Coordinates.Completion
