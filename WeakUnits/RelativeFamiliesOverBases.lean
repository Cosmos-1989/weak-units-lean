module
public import WeakUnits.VariableBaseFamilies

@[expose] public section

/-! # Composition and detection laws for fibrewise equivalences with a varying base -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}

theorem reindex_equiv {p : Map S T} {x y : T.obj 0}
    (h : x = y) {f : Map U (Arc.fibre p x).toSimp} {g : Map U (Arc.fibre p y).toSimp}
    (e : ∀ {n} (z : U.obj n), (f.app z).val = (g.app z).val) :
    HEquiv f ↔ HEquiv g := by
  subst y
  have w : f = g := Map.ext fun z => Subtype.ext (e z)
  rw [w]

def families (B : Bases J C) : Relative.{1,0} where
  Obj := Family B
  Hom := Family.Hom
  one := Family.ident
  mul := Family.compose
  left _ := Family.Hom.ext (J.left _) rfl
  right _ := Family.Hom.ext (J.right _) rfl
  assoc _ _ _ := Family.Hom.ext (J.assoc _ _ _) rfl
  weak := Family.Weak

namespace Family
variable {M N R : Family B}

theorem at_composite (f : M.Hom N) (g : N.Hom R)
    (i : C.Obj) (x : ((B.obj M.parameter).obj i).obj 0) :
    HEquiv ((compose f g).atVertex i x) ↔
      HEquiv ((f.atVertex i x).thenMap (g.atVertex i (((B.map f.base).val i).app x))) :=
  reindex_equiv (p := R.proj.val i) (SmallObject.apply_eq (B.mul f.base g.base) x)
    (fun _ => rfl)

theorem laws (B : Bases J C) (l : Rezk.WeakLaws J) : Rezk.WeakLaws (families B) where
  compose {_ _ _ f g} u v :=
    ⟨l.compose u.1 v.1,fun i x => (at_composite f g i x).mpr ((u.2 i x).comp (v.2 _ _))⟩
  cancel {_ _ _ f g} v w :=
    ⟨l.cancel v.1 w.1,fun i x => HEquiv.cancel_right (v.2 _ _) ((at_composite f g i x).mp (w.2 i x))⟩

theorem ids (B : Bases J C) (h : Rezk.Kan.MG.Ids J) : Rezk.Kan.MG.Ids (families B) := by
  intro M
  refine ⟨h _,fun i x => ?_⟩
  exact (reindex_equiv (p := M.proj.val i) (SmallObject.apply_eq (B.one M.parameter) x)
    (f := (ident M).atVertex i x) (g := identity _) (fun _ => rfl)).mpr
      ⟨identity _,.refl _,.refl _⟩

end Family

end
end WeakUnits.Theta.Bisimplex.Total.Families
