module
public import Geometry.PrescribedObstructionSpace

@[expose] public section

/-! # A single obstruction for the two given maps and their prescribed boundary path -/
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

/-- A reading keeps both maps and the boundary path, including their
endpoint equations. The target of the obstruction is the path space
in the fibre over the initial boundary. -/
structure OrdinaryTest (A : Step p) (b : Fin 2 → (nerve A.collected ⟶ target Y))
    (a : tensorValue (domain A.boundaryPart) Δ[1] ⟶ target Y)
    (w : Reading A.boundaryPart b a) (r : ℕ) : Prop where
  test : Test A w.ends w.path w.agrees r
  solution : HasExtension A b a ↔ Nonempty (compactLifts A w.ends w.path)
  fibre : ∀ {s : (transports A w.ends w.path w.agrees).obj 0} (c : Contraction (finish s)) u,
    ∃ H : ContinuousMap.HomotopyEquiv (SSet.toTop.obj (OrdinarySolutions A b a))
        (Geometry.space (fibreOfConstants (obstruction c u))),
      (realize (Pasting.Fork.last _ _)).hom.comp H.toFun = principal w c
  null : ∀ {s : (transports A w.ends w.path w.agrees).obj 0} (c : Contraction (finish s)) u,
    HasExtension A b a ↔ (realize (obstruction c u)).hom.Nullhomotopic
  period : r = 1 → ∀ {s : (transports A w.ends w.path w.agrees).obj 0}
    (c : Contraction (finish s)) u v, HasExtension A b a ↔ Holonomy.ZeroAt (obstruction c u) v
  automatic : r ≠ 1 → HasExtension A b a
  fills : HasExtension A b a → Fills (OrdinarySolutions A b a)
  contractible : HasExtension A b a ↔ ContractibleSpace (SSet.toTop.obj (OrdinarySolutions A b a))

theorem ordinary_test (w : Reading A.boundaryPart b a) (t : Test A w.ends w.path w.agrees r) :
    OrdinaryTest A b a w r :=
  ⟨t,read_lifts w t,fun c u => read_fibre w c u t,
    fun c u => (read_lifts w t).trans (t.null c u),
    fun z _ c u v => (read_lifts w t).trans (t.period z c u v),
    fun z => (read_lifts w t).mpr (t.automatic z),
    fun h => (extension_parameters w t h).1,read_solution w t⟩

end
end WeakUnits.Geometry.LocalExtension
