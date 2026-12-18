module
public import WeakUnits.NativeNaturality
public import WeakUnits.NerveSection

@[expose] public section

/-! # The global section for the realization functor on arbitrary positive nerves -/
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

open Cells.Native.FourNerve

theorem is_iso (U : Representative X) : Pointwise U.isoTo := by
  intro x
  exact Pasting.HEquiv.of_iso ⟨U.isoTo.val x,U.isoFrom.val x,
    fun t => congrArg (fun r => (Transform.val r x).app t) U.iso_left,
    fun t => congrArg (fun r => (Transform.val r x).app t) U.iso_right⟩

theorem native_object (a : W₄ X) : W₄ (real (representative a).model) :=
  let k := is_complete (representative a).model
  ⟨k,(topRim 3).reflect (f := (representative a).isoTo)
    k.fibrant.injective (admits_realization a).1.fibrant.injective
    (is_iso _) (admits_realization a).2⟩

theorem native_map (a : W₄ X) (b : W₄ Y) (g : Transform X Y) (h : Pointwise g) :
    Pointwise (action (unital a b g)) := by
  have z := (is_iso (representative a)).local.comp
    ((lift a b g).realized_equiv (unital _ _ _) (complete _).complete
      (complete _).complete (weak_target a b g h)).local
  rw [(lift a b g).iso_square] at z
  exact (Local.cancel_right (is_iso _).local z).pointwise (is_complete _) (is_complete _)

def nativeRealized : RelFun models models where
  obj x := ⟨real (Q.obj x).val,native_object x.property⟩
  map g := action (Q.map g).property
  one x := (congrArg (fun p : Cells.FreeComparison.ambient.Hom (Q.obj x) (Q.obj x) =>
    action p.property) (Q.one x)).trans (action_id _)
  mul {x _ z} g k := (congrArg (fun p : Cells.FreeComparison.ambient.Hom (Q.obj x) (Q.obj z) =>
    action p.property) (Q.mul g k)).trans (action_seq _ _)
  weak {x y} g h := native_map x.property y.property g h

def fifth : Ordinary.Leg (diagram nativeRealized) (diagram realization) where
  atObj x := (representative x.property).isoTo
  we _ := is_iso _
  square e _ := ((lift e.a.property e.b.property e.arrow).iso_square (unital _ _ _)).symm

theorem native_chain : Rezk.NaturalChain (.identity models) nativeRealized :=
  .join chain (.rev (.step fifth))

theorem vertical_fifth :
    Nonempty (Coreflection.VerticalHomotopy (Rezk.nerveMap nativeRealized)
      (Rezk.nerveMap realization)) :=
  ⟨Coreflection.bisimplicial fifth weak_laws⟩
end Replacement
end Tower
end
end WeakUnits.Rewriting.Construction
