module
public import WeakUnits.IndexedSectionFamilies

@[expose] public section

/-! # The relative category with tests at the individual labelled simplices -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}
variable {P : Condition}

def systems (B : Bases J C) (P : Condition) : Relative.{1,0} where
  Obj := IndexedFamily B P
  Hom := IndexedFamily.Hom
  one := IndexedFamily.ident
  mul := IndexedFamily.compose
  left _ := IndexedFamily.Hom.ext (J.left _) (fun _ => rfl)
  right _ := IndexedFamily.Hom.ext (J.right _) (fun _ => rfl)
  assoc _ _ _ := IndexedFamily.Hom.ext (J.assoc _ _ _) (fun _ => rfl)
  weak := IndexedFamily.Weak

namespace IndexedFamily
variable {M N R : IndexedFamily B P}

theorem at_composite (f : M.Hom N) (g : N.Hom R)
    (i : C.Obj) (x : ((B.obj M.parameter).obj i).obj n) :
    HEquiv ((compose f g).on i x) ↔
      HEquiv ((f.on i x).thenMap (g.on i (((B.map f.base).val i).app x))) :=
  reindex_equiv (p := (R.proj i).val n) (SmallObject.apply_eq (B.mul f.base g.base) x)
    (fun _ => rfl)

theorem laws (B : Bases J C) (P : Condition) (l : Rezk.WeakLaws J) :
    Rezk.WeakLaws (systems B P) where
  compose {_ _ _ f g} u v := ⟨l.compose u.1 v.1,fun i n x =>
    (at_composite f g i x).mpr ((u.2 i n x).comp (v.2 _ _ _))⟩
  cancel {_ _ _ f g} v w := ⟨l.cancel v.1 w.1,fun i n x =>
    HEquiv.cancel_right (v.2 _ _ _) ((at_composite f g i x).mp (w.2 i n x))⟩

theorem ids (B : Bases J C) (P : Condition) (h : Rezk.Kan.MG.Ids J) :
    Rezk.Kan.MG.Ids (systems B P) := by
  intro M
  refine ⟨h _,fun i n x => ?_⟩
  exact (reindex_equiv (p := (M.proj i).val n) (SmallObject.apply_eq (B.one M.parameter) x)
    (f := (ident M).on i x) (g := identity _) (fun _ => rfl)).mpr
      ⟨identity _,.refl _,.refl _⟩

end IndexedFamily

end
end WeakUnits.Theta.Bisimplex.Total.Families
