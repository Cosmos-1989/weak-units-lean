module
public import Geometry.ArbitraryLocalization
public import Geometry.ReadLocalizedEdges

@[expose] public section

/-! # Recovering ordinary localization from any quasicategorical localization -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {m n k : ℕ}
open Rezk.Kan hiding pre post
variable {X Y Z : SSet.{1}}
variable {F : RelFun C D} {G : RelFun D C}
open SegalFibre (Detected)
open Tamsamani
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi

open SimplicialHo (Related Pair Categorical)
open Joyal.Marked (IsLocalization)
variable {i : original C ⟶ X} {j : original D ⟶ Y} {p : X ⟶ Y} {q : Y ⟶ X}

open SSet (π₀ mapπ₀ mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open Rectangular (edgeAt edgeClasses onPair)

def chosenHo (i : original C ⟶ X) : Base C ⥤ X.HomotopyCategory where
  obj x := mk (i.app _ (CategoryTheory.nerveEquiv.symm x))
  map f := homMk ((CategoryTheory.nerve.edgeMk f).map i)
  map_id x := by
    rw [CategoryTheory.nerve.edgeMk_id]
    exact (congrArg homMk (SSet.Edge.map_id (CategoryTheory.nerveEquiv.symm x) i)).trans
      (SSet.HomotopyCategory.homMk_id _)
  map_comp f g := by
    obtain ⟨t⟩ := (CategoryTheory.nerve.nonempty_compStruct_iff f g (f ≫ g)).mpr rfl
    exact (SSet.HomotopyCategory.homMk_comp_homMk (t.map i)).symm

theorem chosenHo_post (i : original C ⟶ X) (s : X ⟶ Y) :
    chosenHo i ⋙ mapHomotopyCategory s = chosenHo (i ≫ s) := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro x y f
  exact heq_of_eq (SSet.mapHomotopyCategory_map_homMk s
    ((CategoryTheory.nerve.edgeMk f).map i))

theorem intoHo_chosen (C : Ordinary.Relative.{1,0}) [(weak C).IsMultiplicative] :
    intoHo C = chosenHo (quasiUnit C) := rfl

theorem chosenHo_inverts (a : IsLocalization (marked C) i) :
    (weak C).IsInvertedBy (chosenHo i) := by
  intro x y f h
  exact (Joyal.isIso_iff ((CategoryTheory.nerve.edgeMk f).map i)).mpr
    (a.arrows (CategoryTheory.nerve.edgeMk f).edge h)

def chosenWords (a : IsLocalization (marked C) i) : Words C ⥤ X.HomotopyCategory :=
  Categories.lift (chosenHo i) (chosenHo_inverts a)

theorem chosen_factor (a : IsLocalization (marked C) i) :
    includeWords C ⋙ chosenWords a = chosenHo i :=
  Categories.factor _ _

variable [(weak C).IsMultiplicative]

theorem chosen_words_map (a : IsLocalization (marked C) i)
    {r : quasi C ⟶ X} (e : quasiUnit C ≫ r = i) :
    fromWords C ⋙ mapHomotopyCategory r = chosenWords a := by
  apply Categories.cancel
  rw [← CategoryTheory.Functor.assoc, unit_word, chosen_factor, intoHo_chosen,
    chosenHo_post, e]

theorem chosen_equivalence (a : IsLocalization (marked C) i) :
    (chosenWords a).IsEquivalence := by
  obtain ⟨r,e,h⟩ := from_canonical a
  let _ := a.target
  let _ := isQuasi C
  have := Joyal.Marked.on_ho h
  rw [← chosen_words_map a e]
  infer_instance

theorem chosen_localization (a : IsLocalization (marked C) i) :
    (chosenHo i).IsLocalization (weak C) := by
  have := chosen_equivalence a
  exact CategoryTheory.Functor.IsLocalization.of_equivalence_target (includeWords C)
    (weak C) _ (chosenWords a).asEquivalence (eqToIso (chosen_factor a))

end
end WeakUnits.Geometry.Localization
