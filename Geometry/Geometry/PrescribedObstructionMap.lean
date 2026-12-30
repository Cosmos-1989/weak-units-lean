module
public import Geometry.PrescribedObstruction

@[expose] public section

/-! # An explicit obstruction map for arbitrary endpoint transformations -/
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

theorem OrdinaryTest.explicit {w : Reading A.boundaryPart b a} (t : OrdinaryTest A b a w r) :
    ∃ s : (transports A w.ends w.path w.agrees).obj 0,
    ∃ m : Pasting.Map (Bar.nerve (presentations p)) (pathsInFibre s),
      (HasExtension A b a ↔ (realize m).hom.Nullhomotopic) ∧
      (HasExtension A b a ↔ ContractibleSpace (SSet.toTop.obj (OrdinarySolutions A b a))) ∧
      (HasExtension A b a → Fills (OrdinarySolutions A b a)) ∧
      (r = 1 → ∀ v, HasExtension A b a ↔ Holonomy.ZeroAt m v) ∧
      (r ≠ 1 → HasExtension A b a) := by
  obtain ⟨s⟩ := Acyclic.point t.test.criterion.choices.1
  obtain ⟨c⟩ := t.test.criterion.choices.2.2 s
  obtain ⟨u⟩ := Acyclic.point t.test.criterion.choices.2.1
  exact ⟨s,obstruction c u,t.null c u,t.contractible,t.fills,fun d => t.period d c u,t.automatic⟩

def OnMaps (p : Cell P) (Y : Pre (siteCat n)) (r : ℕ) : Prop :=
  (∃ A : Step p, ∀ q, A.old q ↔ Factor P q p) ∧
  ∀ A : Step p, Square A ∧ ∀ (b : Fin 2 → (nerve A.collected ⟶ target Y))
    (a : tensorValue (domain A.boundaryPart) Δ[1] ⟶ target Y),
    (∀ j, embedding A.boundaryPart ≫ b j = time _ j ≫ a) →
    ∃ w : Reading A.boundaryPart b a, OrdinaryTest A b a w r

theorem on_maps (t : ObstructionOnPair p Y r) : OnMaps p Y r := by
  refine ⟨t.1,fun A => ⟨(t.2 A).1,?_⟩⟩
  intro b a d
  let w := reading (no_terminal A) b a d
  exact ⟨w,ordinary_test w ((t.2 A).2 _ _ w.agrees)⟩

end
end WeakUnits.Geometry.LocalExtension
