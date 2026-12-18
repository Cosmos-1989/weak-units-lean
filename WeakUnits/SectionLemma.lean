module
public import WeakUnits.SectionFunctors

@[expose] public section

/-! # The section of Section 13 on complete targets, with naturality on every map -/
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

/-- The four legs X → RX → ΛRX ← RZ → Real(QX). The last functor uses
the selected nerve of the representative defining Q, including its
specified weak-unit markings. No sections in an individual fibre have
to be chosen naturally. -/
theorem chain : Rezk.NaturalChain (.identity models) realization :=
  .join (.step fourth) (.join (.step third) (.join (.rev (.step second)) (.step first)))

/-- Objectwise and morphismwise identification of the section and its realization. -/
theorem section_lemma :
    (∀ x : models.Obj, (Q.obj x).val = (representative x.property).model) ∧
    (∀ {x y : models.Obj} (f : models.Hom x y),
      (Q.map f).val = (lift x.property y.property f).strict) ∧
    (∀ x : models.Obj, (realization.obj x).val = (representative x.property).realization) ∧
    (∀ {x y : models.Obj} (f : models.Hom x y),
      realization.map f = (lift x.property y.property f).realized (unital _ _ _)) ∧
    (∀ {x y : models.Obj} (f : models.Hom x y),
      models.weak f ↔ Cells.FreeComparison.ambient.weak (Q.map f)) ∧
    Rezk.NaturalChain (.identity models) realization :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun f => criterion _ _ f,chain⟩

theorem all_diagrams {J K : CutMaps.Thin} (A : Rezk.Grid models J K) :
    Rezk.Path (Rezk.send (.identity models) A) (Rezk.send realization A) :=
  chain.tests A

theorem localized : Nonempty (Ordinary.Bridge (diagram (.identity models)) (diagram realization)) :=
  chain.global.bridge
end Replacement
end Tower
end
end WeakUnits.Rewriting.Construction
