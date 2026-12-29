module
public import WeakUnits.NaturalWeakMaps

@[expose] public section

/-! # A single natural weak map from a labelled diagram to sections of its total family -/
namespace WeakUnits.Theta.Bisimplex.Total.Families.Labels
open Ordinary (Change Relative)
noncomputable section

variable {C : Cat} {J : Relative.{1,0}} (B : Bases J C)
    (l : Rezk.WeakLaws J) (h : Rezk.Kan.MG.Ids J)

def extendLabels :
    Change (.identity (systems B LocallyConstant)) ((totalOf B).follow (sectionsOf B)) :=
  (looseUnit B h).seq (((unitTransformation B h).before (prepare B)).after (forgetReady B))
    (IndexedFamily.laws B _ l)

def sectionUnit : Change (.identity (labelled B)) ((familyOf B).follow (valuesOf B)) :=
  (inclusion B h).seq (((extendLabels B l h).before (collect B)).after (read B))
    (laws B l)

theorem base_identity (M : System B) :
    ((sectionUnit B l h).val M).base = J.one M.parameter :=
  (congrArg (J.mul (J.one M.parameter)) (J.left (J.one M.parameter))).trans
    (J.left (J.one M.parameter))

end
end WeakUnits.Theta.Bisimplex.Total.Families.Labels
