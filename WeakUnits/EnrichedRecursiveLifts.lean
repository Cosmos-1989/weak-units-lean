module
public import WeakUnits.EnrichedRecursiveStages

@[expose] public section

/-! # A strict lift of the enriched action has the prescribed comparison on all recursively realized homs -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open Outer (CompleteSegal ob)
open Outer.DK (Dense onHom onHomAt sends)
open Pasting (Homotopic HEquiv)
variable {A B : Category n} {X Y : Pre (theta (n+1))}
open Cells.Native.Globular (Display recursive)
open Theta.Direct (Interval)
namespace Stages
variable (P : Display (built A)) (Q : Display (built B))
    (F : Functor A B)
def outerLabel := (built A).val.label PUnit.unit |>.seq (arrow (site (n+1)) P.compare)

theorem label_eq : outerLabel P = P.label := P.agrees

theorem named_eq (x : A.O) :
    (stage P).point x =
    Labels.point (A := front A.O n) (a := PUnit.unit) (N := (baseModel A.op).system)
      (h := Nat.zero_lt_succ n) P.label x := by
  rw [← label_eq]
  rfl

variable (u : (P.lifts Q (onFunctor F)).obj 0) (x y : A.O)

def onHom := Comparison.onPairs (replacement P) (replacement Q) F
  (lift P Q F u) (commutes P Q F u) x y

theorem named (x : A.O) :
    sends (C := theta n) (lift P Q F u) ((replacement P).point x) =
      (replacement Q).point (F.obj x) :=
  Comparison.commutes _ _ _ _ (commutes P Q F u) x

theorem hom_action :
    Interval (((replacement P).fromDisplay (recursive (A.hom x y))).thenMap (onHom P Q F u x y))
      (((recursive (A.hom x y)).action (recursive (B.hom (F.obj x) (F.obj y))) (F.arr x y)).thenMap
        ((replacement Q).fromDisplay (recursive (B.hom (F.obj x) (F.obj y))))) :=
  Comparison.display_natural _ _ _ _ (commutes P Q F u) _ _

theorem hom_criterion :
    Pointwise (onHom P Q F u x y) ↔
      Pointwise ((recursive (A.hom x y)).action (recursive (B.hom (F.obj x) (F.obj y))) (F.arr x y)) :=
  Comparison.detects _ _ _ _ (commutes P Q F u) _ _

theorem criterion : Pointwise (lift P Q F u) ↔ F.DK :=
  Comparison.global_criterion _ _ _ _ (commutes P Q F u)

end Stages
end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
