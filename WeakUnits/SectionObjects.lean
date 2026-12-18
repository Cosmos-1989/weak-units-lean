module
public import WeakUnits.MarkedFunctorLaws

@[expose] public section

/-! # All intermediate realizations satisfy the specified four-dimensional truncation -/
namespace WeakUnits.Rewriting.Construction
open Theta Site Collapse Interval Enriched Boundary Computad NerveStep
variable {X Y Z : Pre (theta 4)}
    {A : Paths X} {A' : Paths Y} {A'' : Paths Z}
    {B : Plane A} {B' : Plane A'} {B'' : Plane A''}
noncomputable section

namespace Tower

open Cellular Erasure
open Theta.SmallObject
open Theta.Positive.Realization.Completion
namespace Replacement

open Representative (W₄ Morphism)
open Theta.Positive Theta.Positive.Realization
open Ordinary (RelFun)
variable {a : W₄ X} {b : W₄ Y} {c : W₄ Z} {f : Transform X Y} {g : Transform Y Z}

open Theta.Positive.Realization (at_shape)

theorem image (k : W₄ X) (l : Outer.CompleteSegal Y) (h : Local f) : W₄ Y := by
  obtain ⟨r,i,j⟩ := h.inverse k.1 l
  have w : Pointwise r := fun t => ⟨f.val t,at_shape j t,at_shape i t⟩
  exact ⟨l,(topRim 3).reflect (f := r) l.fibrant.injective k.1.fibrant.injective w k.2⟩

theorem admits_lambda (a : W₄ X) : W₄ (Lambda.obj (obj X)) :=
  image (stable a) (Lambda.complete _) (Lambda.equivalence _)

theorem admits_realization (a : W₄ X) : W₄ (representative a).realization :=
  ⟨(representative a).complete_realization,
    (representative a).truncated_realization (complete X).complete⟩

theorem admits_bridge (a : W₄ X) : W₄ (realize (representative a).bridgeMarks) := by
  let k := Theta.Positive.Realization.complete (representative a).bridgeMarks
  exact ⟨k,(topRim 3).reflect (f := send (representative a).firstLeg)
    k.fibrant.injective (admits_realization a).1.fibrant.injective
    (representative a).first_pointwise (admits_realization a).2⟩

def replacement : RelFun models models where
  obj x := ⟨_,stable x.property⟩
  map f := map f
  one _ := id _
  mul f g := seq f g
  weak f h := (local_iff f).mp (Pointwise.local h)

def markedReplacement : RelFun models models where
  obj x := ⟨_,admits_lambda x.property⟩
  map f := Lambda.map (map f)
  one _ := (congrArg Lambda.map (id _)).trans (Lambda.map_id _)
  mul f g := (congrArg Lambda.map (seq f g)).trans (Lambda.map_seq _ _)
  weak f h := (Lambda.detects _).mp ((local_iff f).mp (Pointwise.local h)).local

theorem weak_target (a : W₄ X) (b : W₄ Y) (f : Transform X Y) (h : Pointwise f) :
    Pointwise (lift a b f).target :=
  (local_iff f).mp h.local
end Replacement
end Tower
end
end WeakUnits.Rewriting.Construction
