module
public import Geometry.EndpointWords

@[expose] public section

/-! # Action of a small presheaf test on every component of a chosen localization -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
open Rezk.Kan hiding pre post
open SegalFibre (Detected liftSmall lift_detected lift_components across_components)
open Joyal.Marked (IsLocalization)
open Rectangular (edgeAt edgeClasses)
open SSet (π₀ mapπ₀)
open Large (upSet raiseComponents)
open Sites (Presented Mapping)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites
variable {C : Relative.{1,0}} [(weak C).IsMultiplicative]
variable {X : SSet.{1}} {i : original C ⟶ X} {I : Theta.Cat}
variable {P : Presented I} {F : RelFun C (Sites.models P.models)}

variable {p : ∀ x y : C.Obj, HomSpace x y ⟶ imageSpace i x y}
    {r : ∀ x y : C.Obj, imageSpace i x y ⟶ RealizedSpace F x y}
    {x y : C.Obj} {K : SSet.{0}}
    {u : Mapping (F.obj x).obj (F.obj y).obj ⟶ K}

structure ViaTest (P : Presented I) (F : RelFun C (Sites.models P.models))
    (a : IsLocalization (marked C) i) (x y : C.Obj)
    (u : Mapping (F.obj x).obj (F.obj y).obj ⟶ K)
    (t : imageSpace i x y ⟶ upSet K) : Prop where
  detected : Detected t
  generators : ∀ f : C.Hom x y, mapπ₀ t (π₀.mk (imageArrow (i := i) f)) =
    raiseComponents K (π₀.mk (u.app (op ⦋0⦌) (Sites.vertices _ _ (F.map f).hom)))
  words : ∀ (d : Ordinary.FullyFaithful F.induced) (w : C.loc.Hom x y),
    mapπ₀ t (imageWord a w) = raiseComponents K (mapπ₀ u (P.sourceWords d x y w))

theorem AtEndpoints.via {a : IsLocalization (marked C) i} (e : AtEndpoints P F p r)
    (h : Reads a p) (d : Large.IsHomotopyEquivalence u) :
    ViaTest P F a x y u (r x y ≫ liftSmall u) := by
  refine ⟨(e.detects x y).comp (lift_detected d),?_,?_⟩
  · intro f
    rw [SSet.mapπ₀_comp_apply,e.image_arrow h,lift_components]
    rfl
  intro ff w
  rw [SSet.mapπ₀_comp_apply,e.image_word h ff,lift_components]

theorem ViaTest.components {a : IsLocalization (marked C) i} {t v}
    (h : ViaTest P F a x y u t) (k : ViaTest P F a x y u v)
    (d : Ordinary.FullyFaithful F.induced) : mapπ₀ t = mapπ₀ v := by
  funext z
  obtain ⟨w,rfl⟩ := (imageWord_bijective a x y).2 z
  exact (h.words d w).trans (k.words d w).symm

end
end WeakUnits.Geometry.Localization
