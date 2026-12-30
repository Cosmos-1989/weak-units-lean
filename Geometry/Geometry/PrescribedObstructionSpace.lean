module
public import Geometry.ReadColimitExtension

@[expose] public section

/-! # The homotopy fibre comparison holds over evaluation at the principal cell -/
namespace WeakUnits.Geometry.LocalExtension
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Positive.PureSite.Term
open Theta.Positive.PureSite.Term.Colimit
open Sites Sites.Prescribed
open Sites.Inert (domain)
open Sites.Diagrams.Families (tensorValue Fills)
open Pasting (Contraction)
open Pasting.Fillers (finish Acyclic)
variable {n r : ℕ} {P : SetPre (siteCat n)} {p : Cell P}
    {A : Step p} {Y : Pre (siteCat n)}
    {b : Fin 2 → (nerve A.collected ⟶ target Y)}
    {a : tensorValue (domain A.boundaryPart) Δ[1] ⟶ target Y}
open Bar.Diagram.Base

variable (w : Reading A.boundaryPart b a)
    {s : (transports A w.ends w.path w.agrees).obj 0}
    (c : Contraction (finish s)) (u : (intermediate A w.ends w.path w.agrees).obj 0)

/-- Evaluate a family of extensions at the principal globe and use the
chosen boundary transport to put this value in the initial fibre. -/
def principal : C(SSet.toTop.obj (OrdinarySolutions A b a), Geometry.space (pathsInFibre s)) :=
  (realize (value c)).hom.comp w.solutionHomeo.symm.toContinuousMap

theorem read_fibre (t : Test A w.ends w.path w.agrees r) :
    ∃ H : ContinuousMap.HomotopyEquiv (SSet.toTop.obj (OrdinarySolutions A b a))
        (Geometry.space (fibreOfConstants (obstruction c u))),
      (realize (Pasting.Fork.last _ _)).hom.comp H.toFun = principal w c := by
  obtain ⟨J,h⟩ := t.fibre c u
  refine ⟨w.solutionHomeo.symm.toHomotopyEquiv.trans J,?_⟩
  exact congrArg (fun f => ContinuousMap.comp f w.solutionHomeo.symm.toContinuousMap) h

end
end WeakUnits.Geometry.LocalExtension
