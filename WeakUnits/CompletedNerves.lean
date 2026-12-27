module
public import WeakUnits.SegalPresentation

@[expose] public section

/-! # Complete Segal presentations of large relative categories -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
namespace CSS
open Ordinary (RelFun Relative)
variable {C C' D D' : Relative.{1,0}} {F : RelFun C D}

abbrev presentation (C : Relative.{1,0}) := completion (nerve C)
abbrev induced (F : RelFun C D) := map (nerveMap F)
abbrev insert (C : Relative.{1,0}) := unit (nerve C)

theorem isComplete (C : Relative.{1,0}) : Complete (presentation C) := complete _

theorem presentation_property (C : Relative.{1,0}) {Z : Space.{1} 1} (h : Complete Z) :
    Trivial (restrict (insert C) Z) :=
  universal _ h

theorem comparison_criterion (F : RelFun C D) :
    Invertible (induced F) ↔ ∀ {Z : Space.{1} 1}, Complete Z →
      Invertible (restrict (nerveMap F) Z) := complete_iff _

theorem from_vertical {X Y : Space.{1} 1} {f : Hom X Y} (h : VerticalEquivalence f) :
    Invertible f := by
  obtain ⟨s,l,r⟩ := h
  exact ⟨s,of_path l,of_path r⟩

theorem relative (h : VerticalEquivalence (nerveMap F)) :
    Invertible (induced F) :=
  congruence (from_vertical h)

theorem into_complete (d : Invertible (induced F)) {Z : Space.{1} 1} (h : Complete Z) :
    Invertible (restrict (nerveMap F) Z) :=
  (comparison_criterion _).mp d h

theorem natural (F : RelFun C D) :
    (insert C).comp (induced F) = (nerveMap F).comp (insert D) := rfl

theorem identity (C : Relative.{1,0}) : induced (.identity C) = Hom.id _ :=
  Localization.identity _ _

theorem compose (F : RelFun C D) (H : RelFun D D') :
    induced (F.follow H) = (induced F).comp (induced H) :=
  Localization.compose Tests (nerveMap F) (nerveMap H)

end CSS

end
end WeakUnits.Rezk.Kan
