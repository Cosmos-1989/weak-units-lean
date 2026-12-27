module
public import Geometry.HomotopyComparison
public import Geometry.ParametrizedEquivalences

@[expose] public section

/-! # Categorical equivalences on horizontal quasicategories of the localizations -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {m n k : ℕ}
open Rezk.Kan hiding pre post
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
variable {F : RelFun C D} {G : RelFun D C}

open SegalFibre (Detected detect)
open Tamsamani
open Bisimplicial.Ho (action arrow obj arrows)

open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open SimplicialHo (Inverses Categorical)
open Underlying (byMap parameter)

abbrev quasi (C : Relative.{1,0}) := Ho.horizontal (CSS.presentation C)

def inducedQuasi (F : RelFun C D) : quasi C ⟶ quasi D :=
  Ho.horizontalMap (CSS.induced F)

theorem isQuasi (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    (quasi C).Quasicategory := Underlying.underlying (CSS.isComplete C)

structure QuasiPair {X Y : Space.{1} 1} (f : Tamsamani.Hom X Y) (g : Tamsamani.Hom Y X) :
    Prop where
  source : (Ho.horizontal X).Quasicategory
  target : (Ho.horizontal Y).Quasicategory
  witness : Inverses (Ho.horizontalMap f) (Ho.horizontalMap g)
  forward : Categorical (Ho.horizontalMap f)
  backward : Categorical (Ho.horizontalMap g)
  families : ∀ (K : SSet.{1}), (Underlying.parameter (write X) K).Quasicategory ∧
    (Underlying.parameter (write Y) K).Quasicategory ∧ Inverses (byMap f K) (byMap g K)

omit [(weak C).IsMultiplicative] [(weak D).IsMultiplicative] in
theorem via_presentations {X Y : Space.{1} 1} {i : Tamsamani.Hom (MG.ordinary C) X}
    {j : Tamsamani.Hom (MG.ordinary D) Y} {f : Tamsamani.Hom X Y} {g : Tamsamani.Hom Y X}
    (d : MG.Paired F G) (u : MG.Presents i) (v : MG.Presents j)
    (p : Homotopic (i.comp f) ((MG.onOrdinary F).comp j))
    (q : Homotopic (j.comp g) ((MG.onOrdinary G).comp i)) : QuasiPair f g := by
  obtain ⟨l,r⟩ := d.inverses u v p q
  have a := u.complete
  have b := v.complete
  have t := Underlying.inverses a.fibrant b.fibrant l r
  refine ⟨Underlying.underlying a, Underlying.underlying b, t, t.categorical,
    (Underlying.inverses b.fibrant a.fibrant r l).categorical, fun K => ?_⟩
  exact ⟨Underlying.families ((complete_iff X).mpr a) K,
    Underlying.families ((complete_iff Y).mpr b) K,
    Underlying.byMap_inverses a.fibrant b.fibrant l r K⟩

abbrev QuasiComparison (F : RelFun C D) (G : RelFun D C) :=
  QuasiPair (CSS.induced F) (CSS.induced G)

theorem Comparison.quasi (e : Comparison F G) : QuasiComparison F G :=
  via_presentations e.diagrams.localized.higher.higher
    (MG.presents (identities C)) (MG.presents (identities D))
    (f := CSS.induced F) (g := CSS.induced G) (.refl _) (.refl _)

theorem Comparison.categorical (e : Comparison F G) :
    Categorical (inducedQuasi F) ∧ Categorical (inducedQuasi G) :=
  ⟨e.quasi.forward,e.quasi.backward⟩

theorem theorem_1_2_quasi :
    QuasiComparison (Sites.realize 4) Sites.choose := Sites.theorem_1_2.quasi

open scoped Sites.Reflection in
theorem globular_quasi :
    QuasiComparison ((Sites.realize 4).follow (Sites.Reflection.forget 4))
      ((Sites.Reflection.toModels 4).follow Sites.choose) := Sites.Reflection.globular.quasi

theorem proposition_15_1_quasi (n : ℕ) :
    QuasiComparison (Multi.Global.forward n) (Multi.D n) :=
  (Multi.Global.proposition_15_1 n).quasi

theorem corollary_15_2_quasi :
    QuasiComparison ((Multi.realize 4).follow (Multi.D 4))
      ((Multi.Global.forward 4).follow Multi.choose) :=
  Multi.Global.corollary_15_2.quasi

end
end WeakUnits.Geometry.Localization
