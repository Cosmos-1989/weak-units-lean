module
public import WeakUnits.EnrichedRecursiveLifts

@[expose] public section

/-! # The projection from the mapping cylinder to a recursive target respects the specified objects and homs -/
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
abbrev projection := P.back

theorem back_square : (replacement P).map.thenMap (projection P) =
    (onFunctor (Functor.id A)).send.thenMap (stage P).map := by
  rw [maps_id,Globular.Arrow.identity]
  exact P.square

abbrev backHom (x y : A.O) :=
  Comparison.onPairs (replacement P) (stage P) (Functor.id A) (projection P) (back_square P) x y

theorem back_equiv (x y : A.O) : Pointwise (backHom P x y) := by
  refine (Comparison.local_criterion _ _ _ _ (back_square P) x y).mpr ?_
  apply (Globular.Arrow.criterion (Globular.Arrow.id (A.hom x y))).mp
  rw [Globular.Arrow.identity]
  exact fun _ => ⟨Pasting.identity _,.refl _,.refl _⟩

theorem back_natural (x y : A.O) :
    Related (((replacement P).fromDisplay (recursive (A.hom x y))).thenMap (backHom P x y))
      ((stage P).fromDisplay (recursive (A.hom x y))) := by
  refine (Theta.Direct.Interval.related (Comparison.display_natural _ _ _ _ (back_square P)
    (x := x) (y := y) (recursive (A.hom x y)) (recursive (A.hom x y)))).trans ?_
  exact ((recursive (A.hom x y)).action_one).post ((stage P).fromDisplay (recursive (A.hom x y)))

end Stages
end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
