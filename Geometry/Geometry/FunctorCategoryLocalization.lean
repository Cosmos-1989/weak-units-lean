module
public import Geometry.FunctorCategoryAction

@[expose] public section

/-! # Localization with every strict natural transformation and objectwise weak maps -/

namespace WeakUnits.Geometry.Localization.Diagrams
open CategoryTheory Opposite Categories
open scoped Simplicial
open Ordinary (Relative RelFun DiagramInverses SingleRefinement LocalizedInverses)
open Rezk.Kan (RelativeIso)
open Sites.Diagrams (sourceData sourceFunctor)
noncomputable section
variable {J : Type} [Category.{0} J] {I : Relative.{0,0}} {C D E : Relative.{1,0}}

variable {W : MorphismProperty J} {F : RelFun C D} {G : RelFun D C}

theorem laws (W : MorphismProperty J) (c : Rezk.WeakLaws C) :
    Rezk.WeakLaws (relative W C) where
  compose a b x := c.compose (a x) (b x)
  cancel a b x := c.cancel (a x) (b x)

theorem ids (W : MorphismProperty J) (c : Rezk.Kan.MG.Ids C) :
    Rezk.Kan.MG.Ids (relative W C) := fun _ _ => c _

scoped instance mult [h : (weak C).IsMultiplicative] :
    (weak (relative W C)).IsMultiplicative where
  id_mem _ _ := (weak C).id_mem _
  comp_mem _ _ a b x := (weak C).comp_mem _ _ (a x) (b x)

theorem detects (W : MorphismProperty J) (d : Tamsamani.DetectsWeak F) :
    Tamsamani.DetectsWeak (applyTo W F) :=
  fun _ => ⟨fun g x => (d _).mp (g x),fun g x => (d _).mpr (g x)⟩

theorem inverses (W : MorphismProperty J) (d : DiagramInverses F G) :
    DiagramInverses (applyTo W F) (applyTo W G) := by
  have a : DiagramInverses (parse W C) (write W C) :=
    ⟨fun _ _ => .refl _,.refl _⟩
  have b : DiagramInverses (write W D) (parse W D) :=
    ⟨fun _ _ => .refl _,.refl _⟩
  exact (a.comp (Ordinary.Diagrams.inverses (shape W) d)).comp b

theorem refinement (W : MorphismProperty J) (h : SingleRefinement C) :
    SingleRefinement (relative W C) :=
  SingleRefinement.retract (Ordinary.Diagrams.refinement (shape W) h) (parse_write W C)

theorem localized (W : MorphismProperty J) (d : DiagramInverses F G)
    (c : Rezk.WeakLaws C) (e : Rezk.WeakLaws D)
    (i : Rezk.Kan.MG.Ids C) (j : Rezk.Kan.MG.Ids D) :
    LocalizedInverses (applyTo W F) (applyTo W G) :=
  (inverses W d).localize_both (laws W c) (laws W e) (ids W i) (ids W j)

theorem compare [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
    (W : MorphismProperty J) (d : DiagramInverses F G)
    (c : Rezk.WeakLaws C) (e : Rezk.WeakLaws D)
    (i : Rezk.Kan.MG.Ids C) (j : Rezk.Kan.MG.Ids D) :
    Comparison (applyTo W F) (applyTo W G) :=
  compared (Strings.both (localized W d c e i j))

end
end WeakUnits.Geometry.Localization.Diagrams
