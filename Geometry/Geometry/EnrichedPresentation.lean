module
public import Geometry.EnrichedInversion

@[expose] public section

/-! # The complete Segal reflection of the simplicial nerve is an infinity-localization -/

namespace WeakUnits.Geometry.Localization.Enrichment
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan
open Rezk.Kan.Enriched (strings liftOrdinary atDegree)
open Theta.Positive (Theory Related)
open Theta.Positive.Rect.Multi (diagrams)
open SSet.HomotopyCategory (mk homMk)
variable {C : Theta.Cat} {M : Theta.Pre C → Prop} {Z : Tamsamani.Space.{1} 1}
    {X Y : (diagrams M).Obj}

abbrev completion (M : Theta.Pre C → Prop) := CSS.completion (Enriched.strings M)

def embed (M : Theta.Pre C → Prop) :
    Tamsamani.Hom (MG.ordinary (diagrams M)) (completion M) :=
  (liftOrdinary M).comp (CSS.unit _)

theorem marked (P : Theory M) : MG.InvertsMarks (embed M) := by
  intro x h
  exact weak P (CSS.complete _) (CSS.unit _) ((liftOrdinary M).app x)
    ((Theta.Positive.Parameters.enter M (Pasting.simplex 0)).weak _ h)

theorem universal (P : Theory M) (d : CSS.Complete Z) :
    Invertible (MG.testMap (marked P) Z) := by
  have u := (Enriched.lift_equiv P d.fibrant).comp (MG.relative (Theory.model_ids M) d).invertible
  apply ((unmarked P).before Z).zero.cancel_left
  exact (CSS.universal (Enriched.marked M) d).invertible.comp u

theorem presents (P : Theory M) : MG.Presents (embed M) :=
  ⟨CSS.complete _,marked P,fun d => universal P d⟩

end
end WeakUnits.Geometry.Localization.Enrichment
