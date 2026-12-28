module
public import Geometry.TerminalInvariance

@[expose] public section

/-! # Terminal objects in all quasicategorical presentations of the localization -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D : Relative.{1,0}} {T K : SSet.{1}}
open Rezk.Kan hiding pre post
open Joyal.Prism (atPoint endAt)
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

open TerminalPrism (IsTerminalVertex)
open Limits (IsTerminal)

abbrev imageObject (i : original C ⟶ T) (x : Base C) : T _⦋0⦌ :=
  i.app (op ⦋0⦌) (CategoryTheory.nerveEquiv.symm x)

theorem localized_terminal {t : Base C} (h : IsTerminal t) :
    IsTerminalVertex (quasi C) (imageObject (quasiUnit C) t) :=
  (localized_contraction (C := C) h).some.isTerminalVertex

theorem terminal_in_localization {t : Base C} (h : IsTerminal t) (i : original C ⟶ T)
    (d : Joyal.Marked.IsLocalization (marked C) i) :
    IsTerminalVertex T (imageObject i t) := by
  let _ := isQuasi C
  let _ := d.target
  obtain ⟨f,r⟩ := (extends_quasi i).mp d.arrows
  have k := ((isLocalization C).post_iff f).mp (by rw [r]; exact d)
  rw [← r]
  exact (TerminalPrism.terminal_iff f k _).mp (localized_terminal h)

theorem terminal_of_weak {s t : Base C} (h : IsTerminal t) (f : s ⟶ t)
    (w : weak C f) (i : original C ⟶ T)
    (d : Joyal.Marked.IsLocalization (marked C) i) :
    IsTerminalVertex T (imageObject i s) := by
  let _ := d.target
  let e := CategoryTheory.nerve.edgeMk f
  have j : marked C e.edge := w
  have b := (Joyal.isIso_iff (e.map i)).mpr (d.arrows _ j)
  exact TerminalPrism.terminal_of_iso (e.map i) b (terminal_in_localization h i d)

theorem localized_incoming {s t : Base C} (h : IsTerminal t) (f : s ⟶ t)
    (w : weak C f) (i : original C ⟶ T)
    (d : Joyal.Marked.IsLocalization (marked C) i) (x : T _⦋0⦌) :
    SSet.KanComplex (Rectangular.MappingSpace T x (imageObject i s)) ∧
    SegalFibre.Detected (TerminalPrism.forget (Rectangular.MappingSpace T x (imageObject i s))) ∧
    ContractibleSpace (SegalFibre.geom (Rectangular.MappingSpace T x (imageObject i s))) := by
  let _ := d.target
  exact TerminalPrism.incoming_contractible (terminal_of_weak h f w i d) x

end
end WeakUnits.Geometry.Localization
