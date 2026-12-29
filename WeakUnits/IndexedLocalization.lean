module
public import WeakUnits.IndexedLocalEquivalence
public import WeakUnits.GlobalComparison
public import WeakUnits.DiagramLocalizations

@[expose] public section

/-! # Straightening over varying diagrams of spaces with both inverse comparisons natural -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}

open Theta.Direct.Grid (Global)

variable (B)

def sectionsOf := (takeSections B).follow (forgetReady B)
def totalOf := (prepare B).follow (takeDiagonal B)

theorem section_pair (h : Rezk.Kan.MG.Ids J) : Global (takeSections B) (takeDiagonal B) :=
  ⟨Family.values_iff,IndexedFamily.diagonal_iff,.rev (.step (counit B h)),
    .step (unitTransformation B h)⟩

theorem cover_pair (h : Rezk.Kan.MG.Ids J) : Global (forgetReady B) (prepare B) :=
  ⟨fun _ => Iff.rfl,IndexedFamily.resolved_iff,.step (readyUnit B h),.step (looseUnit B h)⟩

theorem comparison (h : Rezk.Kan.MG.Ids J) : Global (sectionsOf B) (totalOf B) :=
  (section_pair B h).thenPair (cover_pair B h)

theorem localized (l : Rezk.WeakLaws J) (h : Rezk.Kan.MG.Ids J) :
    LocalizedInverses (sectionsOf B) (totalOf B) :=
  (comparison B h).diagrams.localize_both (Family.laws B l)
    (IndexedFamily.laws B _ l) (Family.ids B h) (IndexedFamily.ids B _ h)

theorem diagrams_localized (l : Rezk.WeakLaws J) (h : Rezk.Kan.MG.Ids J)
    (I : Relative.{0,0}) :
    LocalizedInverses (Ordinary.Diagrams.post I (sectionsOf B))
      (Ordinary.Diagrams.post I (totalOf B)) :=
  Ordinary.Diagrams.localized I (comparison B h).diagrams (Family.laws B l)
    (IndexedFamily.laws B _ l) (Family.ids B h) (IndexedFamily.ids B _ h)

end
end WeakUnits.Theta.Bisimplex.Total.Families
