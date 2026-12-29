module
public import WeakUnits.LabelledFamilyUnits

@[expose] public section

/-! # Straightening on the full category of operators and labelling simplices -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}
namespace Labels
variable {X Y Z : Pre C}

open Theta.Direct.Grid (Global)
variable (B)

def valuesOf := (sectionsOf B).follow (read B)
def familyOf := (collect B).follow (totalOf B)

theorem regroup (h : Rezk.Kan.MG.Ids J) : Global (read B) (collect B) :=
  ⟨read_iff,Labels.System.induced_iff,.rev (.step (projection B h)),.step (inclusion B h)⟩

theorem label_comparison (h : Rezk.Kan.MG.Ids J) : Global (valuesOf B) (familyOf B) :=
  (comparison B h).thenPair (regroup B h)

theorem labelled_localization (l : Rezk.WeakLaws J) (h : Rezk.Kan.MG.Ids J) :
    LocalizedInverses (valuesOf B) (familyOf B) :=
  (label_comparison B h).diagrams.localize_both (Family.laws B l) (laws B l)
    (Family.ids B h) (ids B h)

theorem labelled_indexed (l : Rezk.WeakLaws J) (h : Rezk.Kan.MG.Ids J)
    (I : Relative.{0,0}) :
    LocalizedInverses (Ordinary.Diagrams.post I (valuesOf B))
      (Ordinary.Diagrams.post I (familyOf B)) :=
  Ordinary.Diagrams.localized I (label_comparison B h).diagrams (Family.laws B l)
    (laws B l) (Family.ids B h) (ids B h)

end Labels
end
end WeakUnits.Theta.Bisimplex.Total.Families
