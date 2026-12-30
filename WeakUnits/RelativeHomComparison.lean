module
public import WeakUnits.RelativeFixedHoms

@[expose] public section

/-! # Invertibility, exact simplices, composition and independence of the vertex transport -/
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
def hom (x y : C.Obj) : Hom (maps h x y) (actual s x y) :=
  (lift P v T R a x y).choose

theorem on_constants (x y : C.Obj) :
    (localizedPoints h x y).comp (hom P v T R a x y) = constant R x y :=
  (lift P v T R a x y).choose_spec.1

theorem commutes (x y : C.Obj) :
    Homotopic ((hom P v T R a x y).comp (Enriched.direct P v (s x) (s y))) (T.action x y) :=
  (lift P v T R a x y).choose_spec.2

theorem equivalence (r : Equivalence F) (x y : C.Obj) : Invertible (hom P v T R a x y) :=
  (Enriched.direct_equivalence P v (s x) (s y)).cancel_right
    ((T.mapping r x y).replace (commutes P v T R a x y).symm)

theorem independent (U : Transport F h (Theory.model_ids M) (Theory.model_laws M) s w e)
    (S : Assignment C (diagrams M) s) (b : Prescribes U S) (x y : C.Obj) :
    Homotopic (hom P v T R a x y) (hom P v U S b x y) :=
  (Enriched.direct_equivalence P v (s x) (s y)).reflect
    ((commutes P v T R a x y).trans
      ((T.action_independent U x y).trans (commutes P v U S b x y).symm))

abbrev compose (h : Ids C) (x y z : C.Obj) :=
  Triangle.compose (CSS.isComplete C) (objectOf h x) (objectOf h y) (objectOf h z)

theorem product (x y z : C.Obj) :
    Homotopic ((compose h x y z).comp (hom P v T R a x z))
      ((prodMap (hom P v T R a x y) (hom P v T R a y z)).comp
        (Enriched.multiply (s x) (s y) (s z))) := by
  have j : Triangle.Preserves (CSS.isComplete (diagrams M))
      (compose h x y z) (T.action x y) (T.action y z) (T.action x z) :=
    Triangle.action T.sent (T.on_objects x) (T.on_objects y) (T.on_objects z) _ _
  have b := Triangle.Composes.change j
    ((commutes P v T R a x y).symm.pre (Triangle.fst _ _))
    ((commutes P v T R a y z).symm.pre (Triangle.snd _ _))
    ((commutes P v T R a x z).symm.pre (compose h x y z))
  have u := Enriched.direct_mul P v (s x) (s y) (s z)
  exact (Enriched.direct_equivalence P v (s x) (s z)).reflect
    (b.trans (u.pre (prodMap (hom P v T R a x y) (hom P v T R a y z))).symm)

end
end WeakUnits.Rezk.Kan.MG.Edges.Comparison
