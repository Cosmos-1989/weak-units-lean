module
public import Geometry.ConcreteLocalizations
public import WeakUnits.GlobeChange
@[expose] public section

/-! # Localization directly onto the full subcategory defined by the top homs -/
namespace WeakUnits.Geometry.DiagramCriterion
open CategoryTheory Opposite Categories Theta Theta.Positive Theta.Positive.Rect.Direct
open WeakUnits.Geometry.Localization
open Ordinary (Relative RelFun)
open scoped Simplicial WeakUnits.Geometry.Strings
noncomputable section
variable {J : Theta.Cat} {P Q : Theta.Pre J → Prop}
open scoped WeakUnits.Geometry.Localization.Wreath
open Theta.Positive.Rect.Direct (category)
variable {C D : Relative.{1,0}}

/-- Forget a condition on objects, retaining every map. -/
def includeModels (h : ∀ X, P X → Q X) : RelFun (category P) (category Q) where
  obj X := ⟨X.val,h _ X.property⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak _ := id

/-- Any localization of the ambient category contains the indicated full
target. Its vertex condition is invariant under isomorphisms in the homotopy
category, and the restriction of the given map is a localization. -/
def FullTarget (F : RelFun C D) (property : Base D → Prop) : Prop :=
  (∃ (Y : SSet.{1}) (j : original D ⟶ Y), Presents D j) ∧
  ∀ {Y : SSet.{1}} {j : original D ⟶ Y}, Presents D j →
    let v := fun x : Base D => j.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm x)
    let W := fun y : Y _⦋0⦌ => ∃ x, property x ∧
      Nonempty (SSet.HomotopyCategory.mk (X := Y) (v x) ≅ SSet.HomotopyCategory.mk (X := Y) y)
    (∀ x, W (v x) ↔ property x) ∧
      ∃! f : original C ⟶ (Joyal.full W : SSet.{1}),
        Presents C f ∧ f ≫ (Joyal.full W).ι = onNerve F ≫ j

section
variable (p : Theory P) (q : Theory Q) (h : ∀ X, P X → Q X)

def returnModels : RelFun (category Q) (category P) where
  obj X := ⟨p.obj X.val, p.model _⟩
  map := p.map
  one X := p.map_id X.val
  mul := p.map_seq
  weak f u := (CommonSpan.weak_iff p _).mpr ((p.detects f).mp
    (p.of_pointwise ((CommonSpan.weak_iff q f).mp u)))

def compareModels : ReflectionData (returnModels p q) (includeModels h) where
  unit := {
    app := fun X => p.unit X.val.val
    naturality := fun _ _ f => (p.natural f).symm }
  fixed y := (CommonSpan.weak_iff q _).mpr ((p.unit_iff (p.fibrant y.val.property)).mpr y.val.property)
  comparison := {
    app := fun X => p.unit X.val.val
    naturality := fun _ _ f => (p.natural f).symm }
  inverse y := (CommonSpan.weak_iff p _).mpr ((p.unit_iff (p.fibrant y.val.property)).mpr y.val.property)

include q in
theorem ambient_laws : (weak (category Q)).IsMultiplicative := by
  rw [category_eq (fun _ e => q.fibrant e)]
  apply Laws.multiply
  exact ⟨fun _ _ => ⟨Pasting.identity _, .refl _, .refl _⟩,fun f g t => (f t).comp (g t)⟩

theorem restriction [(weak (category P)).IsMultiplicative] [(weak (category Q)).IsMultiplicative]
    (p : Theory P) (q : Theory Q) (h : ∀ X, P X → Q X) :
    ImageTest (includeModels h) (fun y => P y.val.val) := by
  have sat : Relative.Saturated (category Q) := by
    rw [category_eq (fun _ e => q.fibrant e)]
    exact Theta.DiagramClasses.saturated _
  let d := compareModels p q h
  refine ⟨d.full.toInverses.categorical,fun x => (d.fixed_iff (exact_marks sat) x).trans ?_⟩
  exact (CommonSpan.weak_iff q _).trans (p.unit_iff (q.fibrant x.val.property))

end

theorem presents_marked {Y : SSet.{1}} {j : original D ⟶ Y} :
    Presents D j ↔ Joyal.Marked.IsLocalization (marked D) j :=
  presents_iff.trans universal_iff

theorem full_on_models [(weak C).IsMultiplicative] [(weak (category P)).IsMultiplicative]
    (p : Theory P) (q : Theory Q) (h : ∀ X, P X → Q X)
    {F : RelFun C (category P)} {G : RelFun (category P) C}
    (e : Localizes F G) (W : Base (category Q) → Prop)
    (test : ∀ x, P x.val.val ↔ W x) : FullTarget (F.follow (includeModels h)) W := by
  let _ := ambient_laws q
  have u (X : Relative.{1,0}) [(weak X).IsMultiplicative] :
      Presents X (quasiUnit X) := presents_marked.mpr (Localization.isLocalization X)
  have eq : SimplicialHo.Inverses (inducedQuasi F) (inducedQuasi G) := by
    apply ((localizes_iff.mp e).2 (presents_iff.mp (u C)) (presents_iff.mp (u _))).2.2
    · unfold Extends
      rw [quasiUnit_natural]
      exact SimplicialHo.Related.refl _
    · unfold Extends
      rw [quasiUnit_natural]
      exact SimplicialHo.Related.refl _
  have im := (restriction p q h).precompose (F := F) eq.categorical
  rw [show (fun x : Base (category Q) => P x.val.val) = W from funext fun x => propext (test x)] at im
  refine ⟨⟨_, _, u _⟩, ?_⟩
  intro Y j hj
  have b := presents_marked.mp hj
  obtain ⟨f, ⟨hf, sq⟩, unique⟩ := im.localizes b
  exact ⟨im.recognizes b,f,⟨presents_marked.mpr hf,sq⟩,fun g k => unique g ⟨presents_marked.mp k.1,k.2⟩⟩

end

open Tamsamani.Recursive.Essential (tupleSets)
open Cells.Algebraic (source)
open Theta.Direct (spaces)
open Tamsamani (DetectsWeak)

/-- Theorem 1.2, including the ambient localization and its exact image. -/
theorem theta_full :
    ∃ (F : RelFun source (spaces 4)) (G : RelFun (spaces 4) source),
      Theta.Direct.Labelled F ∧ DetectsWeak F ∧ DetectsWeak G ∧ Localizes F G ∧ OrdinaryModels F G ∧
      (∀ X, Nonempty (Theta.Direct.GlobeLabels (G.obj X).val X.val)) ∧
      FullTarget (F.follow (includeModels (Q := fun X : Theta.Pre (theta 4) =>
        Theta.Direct.Segal X ∧ Theta.Direct.Axes 4 X) (fun _ h => ⟨h.1,h.2.1⟩)))
        (fun x => Theta.Direct.Top 4 x.val.val) := by
  obtain ⟨F,G,l,h,k,e,o,⟨a,_,w,_⟩,_⟩ := theta_localization
  have p : Theory (Theta.Direct.Models (n := 4)) :=
    (Theory.truncated 4).change fun X => (Theta.Direct.models_iff X).symm
  have q : Theory (fun X : Theta.Pre (theta 4) => Theta.Direct.Segal X ∧ Theta.Direct.Axes 4 X) :=
    (Theory.complete 4).change fun X => (Theta.Direct.complete_iff X).symm
  let _ := ambient_laws p
  have labels (X : (spaces 4).Obj) : Nonempty (Theta.Direct.GlobeLabels (G.obj X).val X.val) :=
    ⟨(l.choose (G.obj X)).along (X := F.obj (G.obj X)) (Y := X) (a X) (w X).1⟩
  exact ⟨F, G, l, h, k, e, o, labels, full_on_models p q _ e _ (fun x =>
    ⟨fun a => a.2.2, fun a => ⟨x.val.property.1,x.val.property.2,a⟩⟩)⟩

/-- Proposition 15.1, with every ambient localization allowed. -/
theorem tuple_full (n : Nat) :
    ∃ (F : RelFun (tupleSets.{0} n) (models n)) (G : RelFun (models n) (tupleSets.{0} n)),
      DetectsWeak F ∧ DetectsWeak G ∧ Localizes F G ∧ OrdinaryModels F G ∧
      FullTarget (F.follow (includeModels (Q := Iterated n) (fun _ h => h.1)))
        (fun x => TopDiscrete n x.val.val) := by
  obtain ⟨F,G,h,k,e,o,_⟩ := tuple_localization n
  have p : Theory (fun X : Theta.Pre (Rect.product n) => Iterated n X ∧ TopDiscrete n X) := by
    apply (Rect.Multi.Presentation.top n).change
    intro X
    rw [Rect.Multi.truncated_iff,iterated_iff]
    exact and_congr_right fun k => (topDiscrete_iff k).symm
  have q : Theory (Iterated n) :=
    (Rect.Multi.Presentation.folded n).change fun X => (iterated_iff X).symm
  let _ := ambient_laws p
  exact ⟨F,G,h,k,e,o,full_on_models p q _ e _ (fun x => ⟨And.right,fun a => ⟨x.val.property,a⟩⟩)⟩

end WeakUnits.Geometry.DiagramCriterion
