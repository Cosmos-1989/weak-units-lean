module
public import Geometry.OtherPointReplacement
public import Geometry.OrdinaryObstruction

@[expose] public section

/-! # The actual derived fibre of constants at the transported obstruction of Lemma 9.2 -/
namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Pasting (Contraction KanObject HEquiv)
open Pasting.Fillers (Acyclic finish terminate basepoint)
open Pasting.Arc (atEnd)

namespace Extension
open Theta.Positive.PureSite.Term
open Theta.Positive.PureSite.Term.Step
variable {n r : ℕ} {P : SetPre (siteCat n)}
    {p : Cell P} {A : Step p} {Y : Pre (siteCat n)}
    {e : Fin 2 → (Theta.Site.space (full A.larger) Y).obj 0}
    {g : (Theta.Site.space A.smaller Y).obj 1}
    {h : ∀ j, (select Y (top A.smaller)).app (e j) = atEnd g j}
open RelativePaths
variable {s t : (A.transports e g h).obj 0} (c : Contraction (finish s))
    (b : (A.choicesSpace e g h).obj 0)
open HomotopicalAlgebra Limits Bar.Diagram.Base
local instance modelForExtensionFibre : ModelCategory SSet.{0} := KanQuillen.model
variable (k : SegalFibrant (system n) Y)

abbrev constantsOnPaths (s : (A.transports e g h).obj 0) :=
  constants (Term.presentations p) (pathSpace s)

abbrev functionPoint := KanQuillen.Sections.point (named (obstructionMap c b))

abbrev valueInPaths := (A.atGlobe e g h).thenMap (inFibre c)

include k

theorem derived_fibre {E F : SSet.{0}}
    {q : E ⟶ diagram (Pasting.functions (Bar.nerve (Term.presentations p)) (pathSpace s))}
    {a : F ⟶ E} {l : F ⟶ diagram (pathSpace s)}
    (j : Δ[0] ⟶ E) (v : j ≫ q = functionPoint c b)
    (w : WeakEquivalence j) (f : Fibration q)
    (t : IsPullback a l q (arrow (constantsOnPaths s))) :
    ∃ u : diagram (A.paths e g) ⟶ F,
      u ≫ l = arrow (valueInPaths c) ∧ WeakEquivalence u := by
  obtain ⟨m,h₁,h₂⟩ := extension_fibre k c b
  obtain ⟨r,z,d⟩ := KanQuillen.Based.derived (named (obstructionMap c b))
    (Pasting.Functions.object (pathSpace_kan k s)) (constantsOnPaths s) j v w f t
  have u := KanQuillen.Based.weak_of_equiv h₁
  exact ⟨arrow m ≫ r,by rw [Category.assoc,z]; exact congrArg arrow h₂,by infer_instance⟩

theorem realized_fibre :
    ∃ H : ContinuousMap.HomotopyEquiv (space (A.paths e g))
        (space (fibreOfConstants (obstructionMap c b))),
      (realize (Pasting.Fork.last _ _)).hom.comp H.toFun = (realize (valueInPaths c)).hom := by
  obtain ⟨m,u,v⟩ := extension_fibre k c b
  refine ⟨equivalence (Pasting.KanTest.of_equiv u),?_⟩
  rw [show valueInPaths c = _ from v.symm,realize_comp]
  rfl

end Extension
end
end WeakUnits.Geometry
