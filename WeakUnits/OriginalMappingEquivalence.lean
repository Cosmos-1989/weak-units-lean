module
public import WeakUnits.OrdinaryEnrichedPoints

@[expose] public section

/-! # A direct homotopy equivalence to the localized mapping space fixing every ordinary morphism -/

namespace WeakUnits.Rezk.Kan.Enriched
open Tamsamani Transfer
open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi (diagrams)
open MG (Chain Labelled)
open Pasting (Simp Map SimpIso KanObject KanFibration TrivialFibration HEquiv)
open Classical
noncomputable section
variable {C : Theta.Cat} {M : Theta.Pre C → Prop} {m n k l : Nat}
  {I : Type} {U : I → (diagrams M).Obj}

open MG (fixedHom onArrows)
variable {X Y : (diagrams M).Obj}

open Theta.Positive.Parameters (const atVertex)
open Theta.Positive (Theory.model_ids)

abbrev localized (X Y : (diagrams M).Obj) := MG.maps (Theory.model_ids M) X Y

/-- The third vertex of the comparison triangle is the actual fixed
arrow fibre of the complete relative nerve. The comparison out of the
original mapping complex can be taken relative to every constant map. -/
theorem relative_triangle (P : Theory M) (h : MG.Presents (via M)) (X Y : (diagrams M).Obj) :
    ∃ f : Hom (asSpace (X.val.maps Y.val)) (localized X Y), Invertible f ∧
      (plain X Y).comp f = MG.localizedPoints (Theory.model_ids M) X Y ∧
      Homotopic (f.comp (MG.atObjects (Theory.model_ids M) h X Y)) (realizeMaps X Y) := by
  have d := MG.atObjects_equivalence (Theory.model_ids M) h X Y
  obtain ⟨f,e,v⟩ := lift_under_mono (plain_mono X Y) (realizeMaps X Y)
    (MG.atObjects (Theory.model_ids M) h X Y) (MG.localizedPoints (Theory.model_ids M) X Y)
    (MG.maps_kan (Theory.model_ids M) X Y) d (comparison_points h X Y)
  exact ⟨f,d.cancel_right ((realizes P X Y).replace v.symm),e,v⟩

def direct (P : Theory M) (h : MG.Presents (via M)) (X Y : (diagrams M).Obj) :=
  (relative_triangle P h X Y).choose

theorem direct_equivalence (P : Theory M) (h : MG.Presents (via M)) (X Y : (diagrams M).Obj) :
    Invertible (direct P h X Y) := (relative_triangle P h X Y).choose_spec.1

theorem direct_point (P : Theory M) (h : MG.Presents (via M)) (f : (diagrams M).Hom X Y) :
    (direct P h X Y).app (p := ()) (k := 0) f.plain =
      (MG.localizedPoints (Theory.model_ids M) X Y).app (p := ()) (k := 0) f :=
  app_eq (n := 0) (p := ()) (k := 0) (relative_triangle P h X Y).choose_spec.2.1 f

theorem unique (P : Theory M) (h : MG.Presents (via M)) (X Y : (diagrams M).Obj)
    {g : Hom (asSpace (X.val.maps Y.val)) (localized X Y)}
    (t : Homotopic (g.comp (MG.atObjects (Theory.model_ids M) h X Y)) (realizeMaps X Y)) :
    Homotopic g (direct P h X Y) :=
  (MG.atObjects_equivalence (Theory.model_ids M) h X Y).reflect
    (t.trans (relative_triangle P h X Y).choose_spec.2.2.symm)

end
end WeakUnits.Rezk.Kan.Enriched
