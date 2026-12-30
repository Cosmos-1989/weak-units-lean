module
public import WeakUnits.ExtractedTranslations

@[expose] public section

/-! # Weak units in the actual hom models coincide with the native weak units -/
namespace WeakUnits.Cells.Native.Enrichment.Extraction
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
open Pasting (HEquiv)
open Pasting.Translation (Test test_iff)
open Labels.Arrays (table liftEntry)
open Shift (includeAt restrictAt view compare comparison)
open Shift.Homs (H multiply compose)
noncomputable section
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {V : Tower w A.next n} {h : d < w}
    (r : (Tower.step h A V).Recursive) (b : d+1+n ≤ w) {a : B} {x y z : A.X a}
    {t : (theta n).Obj}
theorem weak_iff (p : Vertex (H r b x x)) :
    Weak (structureAt r b a) p ↔ Tower.UnitAt r (x := x) (encode r b p) := by
  have id := components r b (times (structureAt r b a) p p) p
  rw [encode_times] at id
  exact ⟨fun q => ⟨id.mp q.idem,fun y t => (left_iff r b p y t).mp (q.left y t),
    fun y t => (right_iff r b p y t).mp (q.right y t)⟩,
    fun q => ⟨id.mpr q.idem,fun y t => (left_iff r b p y t).mpr (q.left y t),
      fun y t => (right_iff r b p y t).mpr (q.right y t)⟩⟩

theorem unit_iff (p : Cells.Hom (Labels.atoms V.system) x x) :
    Tower.UnitAt r p ↔ Weak (structureAt r b a) (decode r b p) := by
  rw [weak_iff,encode_decode]

theorem unital (a : B) : Unital (structureAt r b a) := by
  intro x
  obtain ⟨u,e⟩ := r.admits.units a x
  exact ⟨_,(unit_iff r b u).mp e⟩

end
end WeakUnits.Cells.Native.Enrichment.Extraction
