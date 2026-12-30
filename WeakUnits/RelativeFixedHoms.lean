module
public import WeakUnits.PrecomposePrescriptions
public import WeakUnits.EnrichedComparisonProducts
public import WeakUnits.LocalizedInclusions
public import WeakUnits.KanMappingSpaces
public import WeakUnits.SmallVerticalKan

@[expose] public section

/-! # Compare with the actual enriched homs relative to every prescribed arrow of an arbitrary source -/
namespace WeakUnits.Rezk.Kan.MG.Edges.Comparison
open Tamsamani Transfer
open Ordinary (Relative RelFun)
open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi (diagrams)
open Vertices (Transport)
noncomputable section
variable {C : Relative.{1,0}} {J : Theta.Cat} {M : Theta.Pre J → Prop}
    {F : RelFun C (diagrams M)} {h : Ids C} {s : C.Obj → (diagrams M).Obj}
    {w : ∀ x, (diagrams M).Hom (F.obj x) (s x)} {e : ∀ x, (diagrams M).weak (w x)}
    (P : Theory M) (v : Presents (Enriched.via M))
    (T : Transport F h (Theory.model_ids M) (Theory.model_laws M) s w e)
    (R : Assignment C (diagrams M) s) (a : Prescribes T R)
abbrev actual (s : C.Obj → (diagrams M).Obj) (x y : C.Obj) :=
  Enriched.asSpace ((s x).val.maps (s y).val)

def constant (x y : C.Obj) : Hom (Zero.pointwise (C.Hom x y)) (actual s x y) :=
  ⟨fun {_ k} f => Theta.Positive.Parameters.const (Pasting.simplex k) (R.map f),
    fun _ _ _ => rfl⟩

include a in
theorem boundary (x y : C.Obj) :
    (localizedPoints h x y).comp (T.action x y) =
      (constant R x y).comp (Enriched.direct P v (s x) (s y)) := by
  let u := (localizedPoints h x y).comp (T.action x y)
  let z := (constant R x y).comp (Enriched.direct P v (s x) (s y))
  have eq (f : C.Hom x y) : u.app (p := ()) (k := 0) f = z.app (p := ()) (k := 0) f :=
    (a f).trans (Enriched.direct_point P v (X := s x) (Y := s y) (R.map f)).symm
  apply Hom.ext
  rintro ⟨⟩ k f
  exact (u.nat (p := ()) (q := ()) () (Delta.drop k) f).trans
    ((congrArg ((maps (Theory.model_ids M) (s x) (s y)).res () (Delta.drop k)) (eq f)).trans
      (z.nat (p := ()) (q := ()) () (Delta.drop k) f).symm)

include a in
theorem lift (x y : C.Obj) :
    ∃ r : Hom (maps h x y) (actual s x y),
      (localizedPoints h x y).comp r = constant R x y ∧
      Homotopic (r.comp (Enriched.direct P v (s x) (s y))) (T.action x y) :=
  lift_under_mono (localized_mono h x y) _ _ _
    (Basis.kan_space (Theta.Positive.Entire.mapping_kan _ (P.fibrant (s y).property)))
    (Enriched.direct_equivalence P v (s x) (s y)) (boundary P v T R a x y)

end
end WeakUnits.Rezk.Kan.MG.Edges.Comparison
