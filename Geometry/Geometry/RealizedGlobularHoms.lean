module
public import Geometry.MarkedNerveEmbedding
public import Geometry.Adjunction
public import WeakUnits.ShiftedRealization

@[expose] public section

/-! # Standalone hom categories and the actual marked diagrams and spaces they realize -/
namespace WeakUnits.Geometry.GlobularHoms
open CategoryTheory Sites Theta Theta.Site Theta.Positive Cells.Native
open Sites.MarkedCompletion
noncomputable section
variable {C : Type} {n e v : ℕ} {T : Cells.Signature C e v} {V : Tower v T n}
    (b : e+n ≤ v) (a : C) (r : V.Recursive)
abbrev sectionAt (a : C) (V : Tower v T n) : MarkedCompletion.PositiveDiagram n :=
  ⟨_,V.marks a⟩

def markedIso : GlobularCylinder.diagram (Shift.model V r b a) ≅ sectionAt a V where
  hom := Shift.into (Shift.atWall a b) (Nat.le_of_eq (Nat.zero_add n)) PUnit.unit r
  inv := Shift.back (Shift.atWall a b) (Nat.le_of_eq (Nat.zero_add n)) PUnit.unit r
  hom_inv_id := Shift.into_back _ _ _ _
  inv_hom_id := Shift.back_into _ _ _ _

def realizedIso : (prescribedFunctor n).obj (GlobularCylinder.diagram (Shift.model V r b a)) ≅
    (prescribedFunctor n).obj (sectionAt a V) :=
  (prescribedFunctor n).mapIso (markedIso b a r)

def homeomorphism (t : (theta n).Obj) :
    space (((Shift.model V r b a).val.real PUnit.unit).obj t) ≃ₜ space ((V.real a).obj t) :=
  TopCat.homeoOfIso (SSet.toTop.mapIso ((realizedIso b a r).app (Opposite.op t)))

theorem homeomorphism_apply (t : (theta n).Obj) (x) :
    homeomorphism b a r t x = realize ((Shift.compare b a r).val t) x := rfl

end
end WeakUnits.Geometry.GlobularHoms
