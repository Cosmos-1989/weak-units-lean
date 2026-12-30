module
public import WeakUnits.EnrichedConjugation

@[expose] public section

/-! # Assembly is a relative functor on all strict enriched functors -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open Extraction (enriched category encode)
open ModelFor.RowProduct (width)
open Extraction (onMap revertMap on_revert revert_on)
variable {A B C D : Category n} {M : Model n} {t : (theta n).Obj}
theorem conjugate_id (A : Category n) : conjugate (Functor.id A) = Functor.id (again A) := by
  unfold conjugate
  rw [Functor.id_seq,to_from]

theorem conjugate_seq (F : Functor A B) (G : Functor B C) :
    conjugate (F.seq G) = (conjugate F).seq (conjugate G) := by
  unfold conjugate
  simp only [Functor.seq_assoc]
  rw [← Functor.seq_assoc (fromInput B) (toInput B),from_to,Functor.id_seq]

theorem faithful {X Y : Model (n+1)} {p q : Arrow X Y} (e : onMap p = onMap q) : p = q :=
  (revert_on p).symm.trans ((congrArg revertMap e).trans (revert_on q))

def onFunctor (F : Functor A B) : Arrow (built A) (built B) :=
  revertMap (X := built A) (Y := built B) (conjugate F)

theorem square (F : Functor A B) : onMap (onFunctor F) = conjugate F :=
  on_revert (X := built A) (Y := built B) _

theorem maps_id (A : Category n) : onFunctor (Functor.id A) = Globular.Arrow.id (built A) := by
  apply faithful
  rw [square,conjugate_id,Extraction.identity]

theorem maps_seq (F : Functor A B) (G : Functor B C) :
    onFunctor (F.seq G) = (onFunctor F).seq (onFunctor G) := by
  apply faithful
  rw [Extraction.composition,square,square,square,conjugate_seq]

theorem detects (F : Functor A B) : (onFunctor F).read.DK ↔ F.DK := by
  rw [Extraction.dk,square,conjugate_dk]

def reverse (n : Nat) : Ordinary.RelFun (relative n) (Globular.source (n+1)) where
  obj := built
  map := onFunctor
  one := maps_id
  mul := maps_seq
  weak f := (detects f).mpr

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
