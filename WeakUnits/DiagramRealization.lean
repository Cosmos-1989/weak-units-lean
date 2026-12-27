module
public import WeakUnits.DiagramInverses
public import WeakUnits.NerveLocalPaths

@[expose] public section

/-! # Realization and its section on arbitrary small relative diagrams -/

namespace WeakUnits.Cells.Algebraic
open Ordinary (Relative RelFun OnDiagrams DiagramInverses Zigzag)
open Rewriting.Construction.Tower.Replacement
open Native.FourNerve
noncomputable section

open Rezk.Kan.Selected (middle)
open Theta.Indexed (ModelDiagram)
open Theta.Indexed.SmallTests (tam_chain folded_chain)
open Theta.Positive.Rect.Multi (realizeFour chooseFour split_four)
open Tamsamani.Coordinates.Completion (toTam fromTam tamsamani_section)

theorem unit : OnDiagrams (realizationFunctor.follow sectionFunctor) := by
  intro I u
  obtain ⟨M,⟨l⟩,⟨r⟩⟩ := ModelDiagram.realized_span u.toFun
  let m := middle withHoms_laws (F := u) l
  exact .join (v := m) (.rev (.step ⟨l.val,l.weak,l.natural⟩)) (.step ⟨r.val,r.weak,r.natural⟩)

theorem theta : DiagramInverses realizationFunctor sectionFunctor :=
  ⟨unit,.chain section_chain (.identity _)⟩

theorem four : DiagramInverses realizeFour chooseFour :=
  ⟨unit.trans folded_chain,.chain split_four (.identity _)⟩

theorem sets : DiagramInverses toTam fromTam :=
  ⟨unit.trans tam_chain,.chain tamsamani_section (.identity _)⟩

end
end WeakUnits.Cells.Algebraic
