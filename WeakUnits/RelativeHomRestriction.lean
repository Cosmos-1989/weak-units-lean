module
public import WeakUnits.RelativeHomComparison

@[expose] public section

/-! # Restrict the comparison of the original mapping complexes along a change of source -/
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
theorem all_parameters {x y : C.Obj} (f : C.Hom x y) (k : Nat) :
    (hom P v T R a x y).app (p := ()) (k := k) ((localizedPoints h x y).app f) =
      Theta.Positive.Parameters.const (Pasting.simplex k) (R.map f) :=
  app_eq (n := 0) (on_constants P v T R a x y) (p := ()) (k := k) f

theorem point {x y : C.Obj} (f : C.Hom x y) :
    (hom P v T R a x y).app (p := ()) (k := 0) (localized h f) = (R.map f).plain :=
  all_parameters P v T R a f 0

theorem unit (x : C.Obj) :
    (hom P v T R a x x).app (p := ()) (k := 0) (localized h (C.one x)) =
      (Theta.Transform.id (s x).val).plain :=
  (point P v T R a (C.one x)).trans
    (congrArg (fun f : Theta.Transform (s x).val (s x).val => f.plain) (R.unit x))

variable {D : Relative.{1,0}} (G : RelFun D C) (i : Ids D)

theorem reindex (x y : D.Obj) :
    Homotopic (hom P v (T.reindex G i) (R.reindex G) (a.reindex G i T R) x y)
      ((action G i h x y).comp (hom P v T R a (G.obj x) (G.obj y))) := by
  apply (Enriched.direct_equivalence P v (s (G.obj x)) (s (G.obj y))).reflect
  have q := commutes P v (T.reindex G i) (R.reindex G) (a.reindex G i T R) x y
  rw [T.reindex_action G i x y] at q
  exact q.trans (((commutes P v T R a (G.obj x) (G.obj y)).pre (action G i h x y)).symm)

end
end WeakUnits.Rezk.Kan.MG.Edges.Comparison
