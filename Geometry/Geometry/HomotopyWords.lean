module
public import Geometry.MixedNerve
public import Geometry.QuasiUniversalProperty

@[expose] public section

/-! # Words as the homotopy category of the infinity-categorical localization -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {T K : SSet.{1}}
open Rezk.Kan hiding pre post
open Joyal.Marked (Inverts ExtensionTest IsLocalization inverting)
open SimplicialHo (Inverses Categorical Pair diagrams Related)

open NerveCodes (realize codes decode onNerve)
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

theorem unit_code {A : Type 1} [SmallCategory A] (F : (quasi C).HomotopyCategory ⥤ A) :
    quasiUnit C ≫ codes _ _ F = onNerve (intoHo C ⋙ F) :=
  NerveCodes.on_comp _ F

theorem word_inversion (C : Relative.{1,0}) :
    Joyal.Marked.Inverts (marked C) (onNerve (includeWords C)) := by
  intro s h
  obtain ⟨x,y,f,rfl⟩ := ComposableArrows.mk₁_surjective s
  rw [NerveCodes.on_edge]
  have : IsIso ((includeWords C).map f) := Categories.inverts C f h
  exact NerveCodes.nerve_iso _

theorem words_extension (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    ∃ s : (quasi C).HomotopyCategory ⥤ Words C, intoHo C ⋙ s = includeWords C := by
  obtain ⟨k,e⟩ := (extends_quasi (C := C) (onNerve (includeWords C))).mp (word_inversion C)
  refine ⟨decode k, NerveCodes.onNerve_injective ?_⟩
  rw [← unit_code,decode,Equiv.apply_symm_apply,e]

def toWords (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    (quasi C).HomotopyCategory ⥤ Words C := (words_extension C).choose

theorem toWords_unit (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    intoHo C ⋙ toWords C = includeWords C :=
  (words_extension C).choose_spec

theorem word_section (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    fromWords C ⋙ toWords C = 𝟭 _ := by
  apply Categories.cancel
  rw [← Functor.assoc,unit_word,toWords_unit,Functor.comp_id]

def factorIso {A : Type 1} [SmallCategory A] {F G : (quasi C).HomotopyCategory ⥤ A}
    (h : intoHo C ⋙ F = intoHo C ⋙ G) : F ≅ G :=
  NerveCodes.ofRelated (unique_quasi (C := C) (by rw [unit_code,unit_code,h]))

def word_retraction (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    toWords C ⋙ fromWords C ≅ 𝟭 _ :=
  factorIso (C := C) (by rw [← Functor.assoc,toWords_unit,unit_word,Functor.comp_id])

def wordHo (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    Words C ≌ (quasi C).HomotopyCategory :=
  CategoryTheory.Equivalence.mk (fromWords C) (toWords C)
    (eqToIso (word_section C).symm) (word_retraction C)

instance fromWords_equivalence (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    (fromWords C).IsEquivalence :=
  (wordHo C).isEquivalence_functor

instance intoHo_localization (C : Relative.{1,0}) [(weak C).IsMultiplicative] :
    (intoHo C).IsLocalization (weak C) :=
  Functor.IsLocalization.of_equivalence_target (includeWords C) (weak C) _
    (wordHo C) (eqToIso (unit_word C))

end
end WeakUnits.Geometry.Localization
