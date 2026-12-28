module
public import WeakUnits.UniversalRealizationMaps

@[expose] public section

/-! # Transport all diagram comparisons to a prescribed universal realization -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag Change)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
open WeakUnits.Cells WeakUnits.Cells.Native
open Outer (CompleteSegal)
open Realization (Pointwise Presents insert)
open Realization.Lambda (link)
namespace UniversalRealization
variable (R : UniversalRealization)

def target (A : source.Obj) : (spaces 4).Obj :=
  ⟨Realization.Lambda.obj (R.obj A),(models_iff _).mpr ((Multi.truncated 4).stable
    ((models_iff _).mp (R.models A)) (Realization.Lambda.complete _)
      (Realization.Lambda.unit _) (Realization.Lambda.pointwise (R.complete A)))⟩

def intermediate : RelFun source (spaces 4) where
  obj := R.target
  map f := Realization.Lambda.map (R.map f)
  one A := by rw [R.one,Realization.Lambda.map_id]; rfl
  mul f g := by rw [R.mul,Realization.Lambda.map_seq]; rfl
  weak {A B} f h := by
    apply (weak_iff (X := R.target A) (Y := R.target B) _).mpr
    apply (Realization.Lambda.detects _).mp
    exact Pointwise.local ((weak_iff (X := R.object A) (Y := R.object B) (R.map f)).mp
      ((R.detects_map f).mpr h))

def left : Change forward R.intermediate where
  val A := R.leg A
  weak A := (weak_iff (X := forward.obj A) (Y := R.target A) _).mpr (R.pointwise A)
  natural f := (R.square f).symm

def right : Change R.functor R.intermediate where
  val A := Realization.Lambda.unit (R.obj A)
  weak A := (weak_iff (X := R.object A) (Y := R.target A) _).mpr
    (Realization.Lambda.pointwise (R.complete A))
  natural f := (Realization.Lambda.natural (R.map f)).symm

theorem zigzag : Zigzag forward R.functor :=
  .join (.step R.left) (.rev (.step R.right))

theorem compared : DiagramInverses R.functor backward :=
  ⟨fun I A => (diagrams.1 I A).join ((R.zigzag.post backward).pre A),
    diagrams.2.join (R.zigzag.pre backward)⟩

theorem agree (A : source.Obj) :
    (insert (FourNerve.marks A.val)).seq (arrow (site 4) (R.left.val A)) =
      (R.name A).seq (arrow (site 4) (R.right.val A)) :=
  Realization.Lambda.square _ _ _ _

end UniversalRealization
end
end WeakUnits.Theta.Direct
