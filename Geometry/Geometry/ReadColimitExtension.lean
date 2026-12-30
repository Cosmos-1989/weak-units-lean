module
public import Geometry.ReadHomotopyLifts
public import Geometry.LocalExtensionTheorem

@[expose] public section

/-! # Local extension on the ordinary diagram of all presentations -/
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

theorem no_terminal (A : Step p) (x : A.collected.obj none) : False :=
  ((Attachment.LocalPair.evaluate A.smaller).app x).property.1 rfl

abbrev HasExtension (A : Step p) (b : Fin 2 → (nerve A.collected ⟶ target Y))
    (a : tensorValue (domain A.boundaryPart) Δ[1] ⟶ target Y) :=
  Joins (embedding A.boundaryPart) a (b 0) (b 1)

abbrev OrdinarySolutions (A : Step p) (b : Fin 2 → (nerve A.collected ⟶ target Y))
    (a : tensorValue (domain A.boundaryPart) Δ[1] ⟶ target Y) :=
  Prescribed.solutions (embedding A.boundaryPart) b a

variable (w : Reading A.boundaryPart b a) (t : Test A w.ends w.path w.agrees r)
include t

theorem read_lifts :
    HasExtension A b a ↔ Nonempty (compactLifts A w.ends w.path) :=
  w.lifts.trans t.solution.symm

theorem read_solution :
    HasExtension A b a ↔ ContractibleSpace (SSet.toTop.obj (OrdinarySolutions A b a)) :=
  w.lifts.trans ((contractible_iff t.criterion).trans w.solutionHomeo.contractibleSpace_iff)

theorem extension_parameters (h : HasExtension A b a) :
    Fills (OrdinarySolutions A b a) ∧ ContractibleSpace (SSet.toTop.obj (OrdinarySolutions A b a)) :=
  w.fills (t.criterion.contracts (w.lifts.mp h))

end
end WeakUnits.Geometry.LocalExtension
