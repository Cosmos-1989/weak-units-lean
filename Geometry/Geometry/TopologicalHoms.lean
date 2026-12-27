module
public import Geometry.EndpointSpace
public import Geometry.GeometricPasting
public import Geometry.ConstantNerves
public import WeakUnits.DwyerKan
public import WeakUnits.TruncatedLayers

@[expose] public section

/-! # Geometric hom objects and maps over a specified pair -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive
open Pasting (HEquiv)
open ComponentsOfSpace

open Theta.Strings Theta.Collapse.Wreath
open Outer (CompleteSegal ob)
open Outer.Action (hom srcMap dstMap atPair)
open Outer.DK (onHom sends points)
namespace HomSpace
variable {C : Theta.Cat} {X Y : Pre (wreath C)}

abbrev fixed (X : Pre (wreath C)) (a b : (ob X).obj 0) (x : C.Obj) :=
  Endpoints.fixed (srcMap X x) (dstMap X x) a b

def chart (X : Pre (wreath C)) (a b : (ob X).obj 0) (x : C.Obj) :
    space ((hom X a b).obj x) ≃ₜ fixed X a b x :=
  Endpoints.compare (srcMap X x) (dstMap X x) a b

variable (f : Transform X Y) (a b : (ob X).obj 0) (x : C.Obj)

def induced : C(fixed X a b x, fixed Y (sends f a) (sends f b) x) :=
  ((chart Y _ _ x).toContinuousMap.comp (realize ((onHom f a b).val x)).hom).comp
    (chart X a b x).symm.toContinuousMap

theorem natural (z) :
    induced f a b x (chart X a b x z) =
      chart Y (sends f a) (sends f b) x (realize ((onHom f a b).val x) z) := by
  change chart Y _ _ _ (realize _ ((chart X a b x).symm (chart X a b x z))) = _
  rw [Homeomorph.symm_apply_apply]

theorem value (z) : (induced f a b x z).val = realize (f.val (susp x)) z.val := by
  obtain ⟨v,rfl⟩ := (chart X a b x).surjective z
  rw [natural]
  have e : ((onHom f a b).val x).thenMap (atPair Y (sends f a) (sends f b) x).incl =
      (atPair X a b x).incl.thenMap (f.val (susp x)) := rfl
  have d := (realize_comp ((onHom f a b).val x) (atPair Y (sends f a) (sends f b) x).incl).symm.trans
    ((congrArg realize e).trans (realize_comp (atPair X a b x).incl (f.val (susp x))))
  exact ConcreteCategory.congr_hom d v

theorem equiv (h : HEquiv ((onHom f a b).val x)) :
    ∃ e : ContinuousMap.HomotopyEquiv (fixed X a b x)
        (fixed Y (sends f a) (sends f b) x), e.toFun = induced f a b x := by
  obtain ⟨e,p⟩ := of_hequiv h
  refine ⟨((chart X a b x).symm.toHomotopyEquiv.trans e).trans
    (chart Y (sends f a) (sends f b) x).toHomotopyEquiv,?_⟩
  apply ContinuousMap.ext
  intro z
  exact congrArg (chart Y _ _ x) (ContinuousMap.congr_fun p ((chart X a b x).symm z))

theorem pointwise (w : ∀ t, HEquiv (f.val t))
    {S : Support C} (k : SegalFibrant S.wreathSystem X) (l : SegalFibrant S.wreathSystem Y) :
    ∃ e : ContinuousMap.HomotopyEquiv (fixed X a b x)
        (fixed Y (sends f a) (sends f b) x), e.toFun = induced f a b x :=
  equiv f a b x ((Outer.DK.forward f k l w).2 _ _ _)

end HomSpace
end
end WeakUnits.Geometry
