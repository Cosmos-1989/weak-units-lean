module
public import Geometry.SaturatedModels
public import Geometry.HomotopyWords

@[expose] public section

/-! # Detection of the original weak arrows by all three localization models -/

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

open Ordinary.Relative (Saturated BecomesUnit)
open SSet (coherentIso)
open Cells Cells.Native
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi

variable {a b : Base C}

omit [(weak C).IsMultiplicative] in
theorem iso_word (f : a ⟶ b) :
    BecomesUnit (C := C) (a := a.val) (b := b.val) f ↔ IsIso ((includeWords C).map f) :=
  ⟨fun e => ⟨e⟩,fun e => e.out⟩

theorem iso_ho (f : a ⟶ b) :
    IsIso ((includeWords C).map f) ↔ IsIso ((intoHo C).map f) := by
  rw [← unit_word,Functor.comp_map]
  exact (isIso_iff_of_reflects_iso _ (fromWords C)).symm

theorem iso_edge (f : a ⟶ b) :
    IsIso ((intoHo C).map f) ↔ Joyal.IsoEdge (X := quasi C)
      ((quasiUnit C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :=
  Joyal.isIso_iff ((CategoryTheory.nerve.edgeMk f).map (quasiUnit C))

theorem iso_coherent (f : a ⟶ b) :
    IsIso ((intoHo C).map f) ↔ ∃ t : coherentIso ⟶ quasi C,
      t.app _ coherentIso.hom.edge = (quasiUnit C).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
  let _ := isQuasi C
  exact Joyal.coherent_iff ((CategoryTheory.nerve.edgeMk f).map (quasiUnit C))

def AllTests (f : a ⟶ b) :=
  ∀ (T : SSet.{1}) [T.Quasicategory] (g : original C ⟶ T),
    Joyal.Marked.Inverts (marked C) g →
      Joyal.IsoEdge (X := T) (g.app (op ⦋1⦌) (ComposableArrows.mk₁ f))

theorem all_tests (f : a ⟶ b) : AllTests f ↔ IsIso ((intoHo C).map f) := by
  constructor
  · intro p
    let _ := isQuasi C
    exact (iso_edge f).mpr (p _ _ (isLocalization C).arrows)
  · intro h T t g d
    obtain ⟨k,rfl⟩ := (extends_quasi g).mp d
    exact ((iso_edge f).mp h).map k

structure ExactMarks (C : Relative.{1,0}) [(weak C).IsMultiplicative] : Prop where
  words : ∀ {a b : Base C} (f : a ⟶ b), weak C f ↔ IsIso ((includeWords C).map f)
  homotopy : ∀ {a b : Base C} (f : a ⟶ b), weak C f ↔ IsIso ((intoHo C).map f)
  coherent : ∀ {a b : Base C} (f : a ⟶ b), weak C f ↔ ∃ t : coherentIso ⟶ quasi C,
    t.app _ coherentIso.hom.edge = (quasiUnit C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)
  all : ∀ {a b : Base C} (f : a ⟶ b), weak C f ↔ AllTests f

theorem exact_marks (h : Saturated C) : ExactMarks C := by
  have w : ∀ {a b : Base C} (f : a ⟶ b), weak C f ↔ IsIso ((includeWords C).map f) :=
    fun f => (Saturated.iff h _).trans (iso_word f)
  have t : ∀ {a b : Base C} (f : a ⟶ b), weak C f ↔ IsIso ((intoHo C).map f) :=
    fun f => (w f).trans (iso_ho f)
  exact ⟨w,t,fun f => (t f).trans (iso_coherent f),fun f => (t f).trans (all_tests f).symm⟩

omit [(weak C).IsMultiplicative] in
theorem mult_of_detects (F : RelFun C D) (h : Tamsamani.DetectsWeak F) :
    (weak C).IsMultiplicative where
  id_mem x := (h _).mp (by
    change D.weak (F.map (C.one x.val))
    rw [F.one]
    exact (weak D).id_mem (⟨F.obj x.val⟩ : Base D))
  comp_mem {x y z} f g a b := (h _).mp (by
    change D.weak (F.map (C.mul f g))
    rw [F.mul]
    exact (weak D).comp_mem ((localizer F).functor.map f) ((localizer F).functor.map g)
      (F.weak f a) (F.weak g b))

local instance strictWeak (n : ℕ) : (weak (Globular.source n)).IsMultiplicative :=
  mult_of_detects (Sites.realize n) (Sites.detects_realize n)

theorem strict_marks (n : ℕ) : ExactMarks (Globular.source n) := exact_marks (saturated_strict n)
theorem theta_marks (n : ℕ) : ExactMarks (Sites.thetaModels n) := exact_marks (saturated_theta n)
theorem complete_marks (n : ℕ) : ExactMarks (Multi.complete n) := exact_marks (saturated_complete n)
theorem tamsamani_marks (n : ℕ) : ExactMarks (Multi.tamsamani n) := exact_marks (saturated_tamsamani n)

end
end WeakUnits.Geometry.Localization
