module
public import Geometry.DerivedObstructionFibre
public import WeakUnits.FreeColimitObstruction

@[expose] public section

/-! # The local extension space as a derived fibre in the Kan–Quillen model -/
namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Pasting (Contraction KanObject HEquiv)
open Pasting.Fillers (Acyclic finish terminate basepoint)
open Pasting.Arc (atEnd)

namespace LocalExtension
open Theta.Positive.PureSite.Term
open Theta.Positive.PureSite.Term.Colimit
variable {n r : ℕ} {P : SetPre (siteCat n)}
    {p : Cell P} {A : Step p} {Y : Pre (siteCat n)}
    {e : Fin 2 → (Theta.Site.space (full A.collected) Y).obj 0}
    {g : (Theta.Site.space A.boundaryPart Y).obj 1}
    {h : ∀ j, (select Y (top A.boundaryPart)).app (e j) = atEnd g j}
open RelativePaths
open Bar.Diagram.Base
variable (k : SegalFibrant (system n) Y)
    {s t : (transports A e g h).obj 0} (c : Contraction (finish s))
    (b : (intermediate A e g h).obj 0)

open HomotopicalAlgebra CategoryTheory.Limits
local instance model : ModelCategory SSet.{0} := KanQuillen.model

abbrev value := (atGlobe A e g h).thenMap (carry c)
abbrev point := KanQuillen.Sections.point (named (obstruction c b))

include k

theorem derived_fibre {E F : SSet.{0}}
    {q : E ⟶ diagram (Pasting.functions (Bar.nerve (presentations p)) (pathsInFibre s))}
    {a : F ⟶ E} {l : F ⟶ diagram (pathsInFibre s)}
    (j : Δ[0] ⟶ E) (v : j ≫ q = point c b)
    (w : WeakEquivalence j) (f : Fibration q)
    (t : IsPullback a l q (arrow (constants (presentations p) (pathsInFibre s)))) :
    ∃ u : diagram (paths A e g) ⟶ F, u ≫ l = arrow (value c) ∧ WeakEquivalence u := by
  obtain ⟨m,h₁,h₂⟩ := extension_fibre k c b
  obtain ⟨r,z,d⟩ := KanQuillen.Based.derived (named (obstruction c b))
    (Pasting.Functions.object (paths_kan k s)) (constants (presentations p) (pathsInFibre s)) j v w f t
  have u := KanQuillen.Based.weak_of_equiv h₁
  exact ⟨arrow m ≫ r,by rw [Category.assoc,z]; exact congrArg arrow h₂,by infer_instance⟩

theorem realized_fibre :
    ∃ H : ContinuousMap.HomotopyEquiv (space (paths A e g))
        (space (fibreOfConstants (obstruction c b))),
      (realize (Pasting.Fork.last _ _)).hom.comp H.toFun = (realize (value c)).hom := by
  obtain ⟨m,u,v⟩ := extension_fibre k c b
  refine ⟨equivalence (Pasting.KanTest.of_equiv u),?_⟩
  rw [show value c = _ from v.symm,realize_comp]
  rfl

theorem independence (d : Contraction (finish t)) :
    ∃ H : ContinuousMap.HomotopyEquiv (space (pathsInFibre s)) (space (pathsInFibre t)),
      ∀ u v, ContinuousMap.Homotopic
        (H.toFun.comp (realize (obstruction c u)).hom) (realize (obstruction d v)).hom := by
  obtain ⟨f,m,_,_,u⟩ := change_transport k c d
  refine ⟨equivalence (Pasting.KanTest.of_equiv m),fun a b => ?_⟩
  have j := realize_homotopic (u a b)
  rw [realize_comp] at j
  exact j

end LocalExtension
end
end WeakUnits.Geometry
