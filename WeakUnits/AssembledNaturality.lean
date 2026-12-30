module
public import WeakUnits.AssembledAction

@[expose] public section

/-! # The enriched mapping-space comparison is natural and detects local equivalences -/
namespace WeakUnits.Cells.Native.Enrichment.Reconstruction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
noncomputable section
variable {n : Nat}
open Extraction (enriched category encode)
open ModelFor.RowProduct (width)
open Extraction (decode remember eval_lower)
open ModelFor.Enriched (lower outer)
open Tower (Strict)
variable {A B : Category n} {t : (theta n).Obj} (F : Functor A B)
open Pasting (Homotopic HEquiv)

theorem natural (x y : A.O) (t : (theta n).Obj) :
    Homotopic (((compareHom A x y).val t).thenMap ((homAction F x y).val t))
      (((F.arr x y).send.val t).thenMap ((compareHom B (F.obj x) (F.obj y)).val t)) := by
  have s := Labels.commutes (m := (component F).onNerve) (p := objectMap F)
    (h := Nat.zero_lt_succ n) (D := system A) (D' := system B)
    (a := PUnit.unit) (preserves F) x y t
  exact (s.pre ((send (fromHom A.op x y)).val t)).trans (Homotopic.of_eq
    (congrArg (fun v => (Transform.val v t).thenMap ((inc B (F.obj x) (F.obj y)).val t))
      (on_homs F x y)))

theorem hom_dk (x y : A.O) : Pointwise (homAction F x y) ↔ (F.arr x y).read.DK := by
  rw [← (F.arr x y).criterion]
  constructor
  · intro g t
    exact HEquiv.cancel_right (hom_equiv B (F.obj x) (F.obj y) t)
      (HEquiv.transport (natural F x y t) ((hom_equiv A x y t).comp (g t)))
  intro g t
  exact HEquiv.cancel_left (hom_equiv A x y t)
    (HEquiv.transport (natural F x y t).symm ((g t).comp (hom_equiv B (F.obj x) (F.obj y) t)))

end
end WeakUnits.Cells.Native.Enrichment.Reconstruction
