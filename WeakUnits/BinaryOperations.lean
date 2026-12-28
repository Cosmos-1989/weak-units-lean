module
public import WeakUnits.NativeColumns
public import WeakUnits.SelectorGround
public import WeakUnits.NativeBeadReading

@[expose] public section

variable {width : Nat}

/-! # Binary operations on strict positive nerves -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
noncomputable section

open Theta.Positive Family
namespace Native.Labels
open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
open Outer.DK (sends onHomAt)
open Pasting (HEquiv)


namespace Binary
open Assembly (pairMarks)
variable {B C R : Type} {d n : Nat} {S : Signature B d width} {T : Signature C d width} {U : Signature R d width}
    {a : B} {b : C} {z : R}
    {M : System S (site n)} {L : System T (site n)} {P : System U (site n)}
    {D : FamilyOf M} {E : FamilyOf L} {F : FamilyOf P}

abbrev Op (M : System S (site n)) (a : B) (L : System T (site n)) (b : C)
    (P : System U (site n)) (z : R) :=
  ∀ t, (M.atShape t).X a → (L.atShape t).X b → (P.atShape t).X z

def Computes (f : Marking.Hom (pairMarks (D a) (E b)) (F z)) (w : Op M a L b P z) :=
  ∀ t x y, (f.map.val t).app (m := 0) (x,y) = w t x y

def Effective (D : FamilyOf M) (E : FamilyOf L) (F : FamilyOf P) (w : Op M a L b P z) :=
  ∃ f : Marking.Hom (pairMarks (D a) (E b)) (F z), Computes f w ∧ Pointwise (send f)

theorem Computes.unique {f g : Marking.Hom (pairMarks (D a) (E b)) (F z)}
    {w : Op M a L b P z} (cf : Computes f w) (cg : Computes g w) : f = g := by
  apply Marking.Hom.ext
  apply Mor.ext
  rintro t m ⟨x,y⟩
  exact ((f.map.val t).natural (Pasting.Arrow.drop m) (x,y)).trans
    (((cf t x y).trans (cg t x y).symm).trans
      ((g.map.val t).natural (Pasting.Arrow.drop m) (x,y)).symm)

theorem Computes.iff {f : Marking.Hom (pairMarks (D a) (E b)) (F z)}
    {w : Op M a L b P z} (cf : Computes f w) :
    Pointwise (send f) ↔ Effective D E F w := by
  refine ⟨fun h => ⟨f,cf,h⟩,?_⟩
  rintro ⟨g,cg,h⟩
  rwa [cf.unique cg]

end Binary

end Native.Labels
end
end WeakUnits.Cells
