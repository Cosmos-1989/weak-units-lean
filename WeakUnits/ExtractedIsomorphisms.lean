module
public import WeakUnits.ExtractedWeakUnits

@[expose] public section

/-! # Isomorphism of objects in the ordinary truncation of an enrichment -/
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
def Isomorphic {O : Type} {F : O → O → Model n} (D : Operation F) (x y : O) : Prop :=
  ∃ p : Vertex (F x y), ∃ q : Vertex (F y x), Weak D (times D p q) ∧ Weak D (times D q p)

theorem composites (p : Vertex (H r b x y)) (q : Vertex (H r b y x)) :
    Weak (structureAt r b a) (times (structureAt r b a) p q) ↔
      Acts (Labels.atoms V.system) ⟨d,h⟩ rfl (Labels.ClassOf V.marks)
        (Cells.times (Labels.atoms V.system) ⟨d,h⟩ rfl (encode r b p) (encode r b q)) := by
  rw [weak_iff,encode_times]
  exact r.weak _

theorem equivalent (x y : A.X a) :
    Isomorphic (structureAt r b a) x y ↔ Tower.Coord.equivalent (Tower.step h A V) a x y := by
  rw [← Tower.Coord.related r,Labels.adjacent _ r.correct]
  constructor
  · rintro ⟨p,q,f,g⟩
    exact ⟨encode r b p,encode r b q,(composites r b p q).mp f,(composites r b q p).mp g⟩
  rintro ⟨p,q,f,g⟩
  refine ⟨decode r b p,decode r b q,(composites r b _ _).mpr ?_,(composites r b _ _).mpr ?_⟩
  · rw [encode_decode,encode_decode]
    exact f
  · rw [encode_decode,encode_decode]
    exact g

end
end WeakUnits.Cells.Native.Enrichment.Extraction
