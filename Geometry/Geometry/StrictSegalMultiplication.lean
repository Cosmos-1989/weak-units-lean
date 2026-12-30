module
public import Geometry.StrictRowFibre
public import WeakUnits.RowBinaryComposition

@[expose] public section

/-! # The strict Segal limit and the recursive composition arrow give the same product -/
namespace WeakUnits.Geometry.GlobularRows.Composition
open CategoryTheory Limits Theta Theta.Positive Cells.Native
open StrictProducts (Source obj)
open GlobularRows.Spine (level)
open Cells.Native.Globular (Arrow)
open ModelFor.Horizontal (root alongFace)
open ModelFor.Endpoints (hom name inc)
open Unital.Blocks (pick)
noncomputable section
variable {n : ℕ} {A : Cells.Layer (Cells.initial (n+1))} {W : Tower (n+1) A.next n}
    {h : 0 < n+1} (r : (Tower.step h A W).Recursive) (x y z : A.X PUnit.unit)
    {T : Source n}
open Ends (row fibre inclusion)
open Spine (index level segal)
open ModelFor.RowProduct (sides vertices diagonal)
open Multi.Iteration (line)
variable (p : T ⟶ fibre r x y) (q : T ⟶ fibre r y z)
def legs : ∀ i : (line 2).L, T ⟶ (index ⟨root r⟩ 2).left i
  | .inl j => vertices r x y z j
  | .inr j => sides r (x := x) (y := y) (z := z) p q j

def data : Spine.Strings ⟨root r⟩ 2 :=
  Multifork.ofι (index ⟨root r⟩ 2) T (legs r x y z p q) (by
    rintro ⟨i,j⟩
    refine Fin.cases ?_ (fun k => ?_) j
    · exact (ModelFor.RowProduct.start r (x := x) (y := y) (z := z) p q i).trans
        (Category.comp_id (legs r x y z p q (.inl i.castSucc))).symm
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      exact (ModelFor.RowProduct.finish r (x := x) (y := y) (z := z) p q i).trans
        (Category.comp_id (legs r x y z p q (.inl i.succ))).symm)

def long : row r 2 ⟶ row r 1 := alongFace (root r) diagonal

theorem composition :
    (Spine.segal ⟨root r⟩ 2).lift (data r x y z p q) ≫ long r =
      (StrictProducts.limitFan _ _).lift (BinaryFan.mk p q) ≫
        (GlobularHoms.enriched r (by omega) PUnit.unit).mul x y z ≫ Ends.inclusion r x z := by
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact ModelFor.RowProduct.multiplication r (x := x) (y := y) (z := z) p q

end
end WeakUnits.Geometry.GlobularRows.Composition
