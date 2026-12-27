module
public import WeakUnits.RelativeCellSpan
public import WeakUnits.LocalizedInverses
public import WeakUnits.DirectComparison

@[expose] public section

/-! # Theorem 1.2 on the cellwise source and complete Θ₄-spaces -/

namespace WeakUnits.Cells.Algebraic
open Ordinary (Relative RelFun DiagramInverses LocalizedInverses)
open Rewriting.Construction.Tower.Replacement
open Theta Theta.Indexed
noncomputable section

/-- Realization on objects with only the intrinsic cell conditions. -/
def realize : RelFun source models := toRecursive.follow realizationFunctor

/-- The functorial strict representative of the complete Θ₄-space. -/
def choose : RelFun models source := sectionFunctor.follow fromRecursive

theorem reflects : Tamsamani.DetectsWeak realize ∧ Tamsamani.DetectsWeak choose :=
  ⟨fun {A B} f => realizes_iff (A := toRecursive.obj A) (B := toRecursive.obj B)
    (toRecursive.map f),fun f => section_iff f⟩

open Ordinary (Change)

/-- Apply Proposition 12.3 over one common injective diagram. Thus
each comparison on the strict side already has the shape of a span. -/
theorem section_span {I : Relative.{0,0}} (u : RelFun I source) :
    ∃ M : RelFun I source, Nonempty (Change M u) ∧
      Nonempty (Change M (u.follow (realize.follow choose))) := by
  let A : Fin 2 → RelFun I source :=
    Fin.cases u (Fin.cases (u.follow (realize.follow choose)) (fun i => Fin.elim0 i))
  let X := (recDiagram u.toFun).realized
  have s : ∀ j, CompleteDiagram.Comparison (recDiagram (A j).toFun).realized X.common :=
    Fin.cases X.standard (Fin.cases X.sections (fun i => Fin.elim0 i))
  let b (j) := (recDiagram (A j).toFun).labelled (s j)
  have k : ∀ j a, ComponentComparison ((b j).mark a) :=
    fun j a => canonical_comparison ((A j).obj a).property.recursive ((s j).present a)
  have p : PresentsEach X.target :=
    fun a => ⟨X.source a,(X.obj a).property.1,(X.obj a).property.2,⟨X.present a⟩⟩
  obtain ⟨M,m⟩ := relative_span A (JointSite.injective X.inj) p b k
  exact ⟨M,m 0,m 1⟩

theorem theta_diagrams : DiagramInverses realize choose := by
  refine ⟨?_,.chain section_chain (.identity _)⟩
  intro I u
  obtain ⟨M,⟨a⟩,⟨b⟩⟩ := section_span u
  exact .join (.rev (.step a)) (.step b)

open Rezk.Kan
/-- The two specified functors give inverse maps on localized diagrams
of spaces and an adjoint equivalence of ordinary localizations. -/
theorem theorem_1_2 : LocalizedInverses realize choose :=
  theta_diagrams.localize_both laws weak_laws ids MG.theta_ids

end
end WeakUnits.Cells.Algebraic
