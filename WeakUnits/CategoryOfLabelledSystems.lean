module
public import WeakUnits.GlobalLabelledFamilies

@[expose] public section

/-! # The relative category of simplex-local functors and natural transformations -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}
namespace Labels
variable {X Y Z : Pre C}

open Labels.System (faithful induced_identity induced_comp induced_iff)

def labelled (B : Bases J C) : Relative.{1,0} where
  Obj := System B
  Hom := System.Hom
  one := System.ident
  mul := System.comp
  left f := by
    apply faithful
    erw [induced_comp,induced_identity]
    exact (systems B LocallyConstant).left f.induced
  right f := by
    apply faithful
    erw [induced_comp,induced_identity]
    exact (systems B LocallyConstant).right f.induced
  assoc f g h := by
    apply faithful
    erw [induced_comp,induced_comp,induced_comp,induced_comp]
    exact (systems B LocallyConstant).assoc f.induced g.induced h.induced
  weak := System.Weak

theorem laws (B : Bases J C) (l : Rezk.WeakLaws J) : Rezk.WeakLaws (labelled B) where
  compose {_ _ _ f g} h k := by
    apply (induced_iff (System.comp f g)).mp
    erw [induced_comp]
    exact (IndexedFamily.laws B LocallyConstant l).compose ((induced_iff f).mpr h)
      ((induced_iff g).mpr k)
  cancel {_ _ _ f g} h k := by
    have t := (induced_iff (System.comp f g)).mpr k
    erw [induced_comp] at t
    exact (induced_iff f).mp ((IndexedFamily.laws B LocallyConstant l).cancel
      ((induced_iff g).mpr h) t)

theorem ids (B : Bases J C) (h : Rezk.Kan.MG.Ids J) : Rezk.Kan.MG.Ids (labelled B) := by
  intro M
  apply (induced_iff (System.ident M)).mp
  erw [induced_identity]
  exact IndexedFamily.ids B LocallyConstant h _

def collect (B : Bases J C) : RelFun (labelled B) (systems B LocallyConstant) where
  obj := System.family
  map := System.Hom.induced
  one := induced_identity
  mul := induced_comp
  weak f := (induced_iff f).mpr

end Labels
end
end WeakUnits.Theta.Bisimplex.Total.Families
