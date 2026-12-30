module
public import Geometry.BasedDetection
public import Geometry.PrescribedObstructionMap
public import Geometry.TowerLiftObstructions

@[expose] public section

/-! # Testing the same obstruction by a based homotopy and by fibre components -/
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

theorem OrdinaryTest.based {w : Reading A.boundaryPart b a} (t : OrdinaryTest A b a w 1)
    (d : HasRoutes p) {s : (transports A w.ends w.path w.agrees).obj 0}
    (c : Contraction (finish s)) u v :
    (HasExtension A b a ↔ Holonomy.BasedNull (obstruction c u) v) ∧
    (HasExtension A b a ↔ Function.Injective (includeLoops (obstruction c u) v).components) := by
  obtain ⟨i,h⟩ := d
  obtain ⟨k,l⟩ := t.test.criterion.level s
  let y := (obstruction c u).app v
  have z : Pasting.Truncated (closedPaths y) := (closedIso y).symm.truncated (l y y)
  have e := (t.period rfl c u v).trans (Holonomy.zero_iff_based k v (nerve_connected h v) z)
  exact ⟨e,e.trans (Holonomy.based_iff_components k v (nerve_connected h v) z)⟩

def BasedOnMaps (p : Cell P) (Y : Pre (siteCat n)) : Prop :=
  ∀ (A : Step p) (b : Fin 2 → (nerve A.collected ⟶ target Y))
    (a : tensorValue (domain A.boundaryPart) Δ[1] ⟶ target Y),
    (∀ j, embedding A.boundaryPart ≫ b j = time _ j ≫ a) →
    ∃ w : Reading A.boundaryPart b a, OrdinaryTest A b a w 1 ∧
      ∃ s : (transports A w.ends w.path w.agrees).obj 0,
      ∃ m : Pasting.Map (Bar.nerve (presentations p)) (pathsInFibre s),
        (HasExtension A b a ↔ (realize m).hom.Nullhomotopic) ∧
        ∀ v, (HasExtension A b a ↔ Holonomy.BasedNull m v) ∧
          (HasExtension A b a ↔ Function.Injective (includeLoops m v).components) ∧
          (HasExtension A b a ↔ Holonomy.ZeroAt m v)

theorem based_on_maps (k : OnMaps p Y 1) (d : HasRoutes p) : BasedOnMaps p Y := by
  intro A b a e
  obtain ⟨w,t⟩ := (k.2 A).2 b a e
  obtain ⟨s⟩ := Acyclic.point t.test.criterion.choices.1
  obtain ⟨c⟩ := t.test.criterion.choices.2.2 s
  obtain ⟨u⟩ := Acyclic.point t.test.criterion.choices.2.1
  exact ⟨w,t,s,obstruction c u,t.null c u,fun v =>
    ⟨(t.based d c u v).1,(t.based d c u v).2,t.period rfl c u v⟩⟩

end
end WeakUnits.Geometry.LocalExtension
