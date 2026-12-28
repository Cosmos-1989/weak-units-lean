module
public import WeakUnits.IntrinsicChoice

@[expose] public section

variable {width : Nat}

/-! # Cancellation in the ordinary endomorphism classes of a tower -/

namespace WeakUnits.Cells.Native.J
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf atoms down)
open Labels.Arrays
open Labels.Arrays.PointModel (indiscrete level vertex selectObj)
noncomputable section
variable {B C : Type} {d m n : Nat} {S : Signature B d width} {T : Signature C d width}
    {A : Layer S} {a : B}

open Labels.Arrays.PointModel
open Tower (Strict)
open Tower.Coord

variable {U : Tower width A.next n} {h : d < width} {x : A.X a} {e : d+1+n ≤ width}
    {q : U.layer.X (bd x x)}


/-- The same single test needs only cancellation modulo equivalence. -/
theorem endomorphism_cancel [UpToFour width] (r : Cellular U) (g : ClosedAt h U a)
    {p : Cells.Hom U.layer x x} (s : Choice e U p) (v : passes h s)
    (q : Cells.Hom U.layer x x) (t : Choice e U q) :
    let mul := U.layer.op (high h x x x)
    let rel := equivalent U (bd x x)
    (passes h t ↔ rel (mul q q) q ∧ ∀ i j, rel (mul q i) (mul q j) → rel i j) ∧
    (passes h t ↔ rel (mul q q) q ∧ ∀ i j, rel (mul i q) (mul j q) → rel i j) := by
  have R := (cellular_iff U).mp r
  have u := (unit_class r g s v p s).1.mp v
  have k := unit_class r g s v q t
  have chain {i j m z : Cells.Hom U.layer x x}
      (a : equivalent U (bd x x) i m) (b : equivalent U (bd x x) j z)
      (c : equivalent U (bd x x) i j) : equivalent U (bd x x) m z :=
    (classes R _ _ _).mp (((classes R _ _ _).mpr a).symm.trans
      (((classes R _ _ _).mpr c).trans ((classes R _ _ _).mpr b)))
  have meet {i j z : Cells.Hom U.layer x x}
      (a : equivalent U (bd x x) i z) (b : equivalent U (bd x x) j z) :
      equivalent U (bd x x) i j :=
    (classes R _ _ _).mp (((classes R _ _ _).mpr a).trans ((classes R _ _ _).mpr b).symm)
  exact ⟨⟨fun l => ⟨l.1,fun i j => chain ((k.1.mp l).1 x i) ((k.1.mp l).1 x j)⟩,
    fun ⟨l,b⟩ => k.2.mpr (b q p (meet l (u.2 x q)))⟩,
    ⟨fun l => ⟨l.1,fun i j => chain ((k.1.mp l).2 x i) ((k.1.mp l).2 x j)⟩,
    fun ⟨l,b⟩ => k.2.mpr (b q p (meet l (u.1 x q)))⟩⟩

end
end WeakUnits.Cells.Native.J
