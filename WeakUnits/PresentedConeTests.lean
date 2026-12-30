module
public import WeakUnits.TransportLocalizedLimits

@[expose] public section

/-! # Mapping-space tests through an arbitrary presenting relative equivalence -/
namespace WeakUnits.Rezk.Kan.Enriched.ViaModels
open Ordinary (Relative RelFun)
open Tamsamani Transfer
open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi (diagrams)
noncomputable section
variable {C : Theta.Cat} {M : Theta.Pre C → Prop} {A : Relative.{1,0}}
    {F : RelFun A (diagrams M)} {h : MG.Ids A} {X Y : A.Obj} {I : Type} {R : I → A.Obj}

def selfComparison (P : Theory M) (k : MG.Ids (diagrams M)) (p : MG.Presents (via M)) :
    Comparison (.identity (diagrams M)) k where
  theory := P
  presents := p
  equivalence := fun {_} _ => .id _
  injective := fun e => e

variable (P : Theory M) (k : MG.Ids (diagrams M)) (p : MG.Presents (via M))
    (e : MG.Equivalence F)

include P k p e

theorem product_test (u : ∀ i, A.Hom Y (R i)) (X : A.Obj) :
    Invertible (testCone h (Y := Y) (R := R) u X) ↔
    Invertible (cone F (Y := Y) (R := R) u X) :=
  (MG.transport_cone F h k e (Y := Y) (R := R) u X).trans
    (cone_iff (selfComparison P k p) (Y := F.obj Y) (R := fun i => F.obj (R i))
      (fun i => F.map (u i)) (F.obj X))

theorem sum_test (u : ∀ i, A.Hom (R i) X) (Y : A.Obj) :
    Invertible (testCocone h (X := X) (R := R) u Y) ↔
    Invertible (cocone F (X := X) (R := R) u Y) :=
  (MG.transport_cocone F h k e (X := X) (R := R) u Y).trans
    (cocone_iff (selfComparison P k p) (X := F.obj X) (R := fun i => F.obj (R i))
      (fun i => F.map (u i)) (F.obj Y))

end
end WeakUnits.Rezk.Kan.Enriched.ViaModels
