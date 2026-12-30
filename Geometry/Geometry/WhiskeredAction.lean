module
public import Geometry.DirectedAction

@[expose] public section

/-! # Left and right whiskering of represented transformations -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
variable {X Y Z T : SSet.{1}} {a b c : X.HomotopyCategory}
open SimplicialHo
open SSet.HomotopyCategory (mk objEquiv homMk)
open Joyal.Prism (atPoint endAt Good)
variable {K : SSet.{1}}
    {F G : Diag Y T ⥤ Diag X T} {α : F ⟶ G} {p : Δ[1] ⊗ X ⟶ Y}

theorem pull_id (X T : SSet.{1}) : pull (𝟙 X) T = 𝟭 _ := by
  rw [pull,pre_id,NatTrans.id_app,map_id]

theorem pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (T : SSet.{1}) :
    pull (f ≫ g) T = pull g T ⋙ pull f T := by
  unfold pull
  rw [pre_map,NatTrans.comp_app,map_comp]

theorem pull_named (f : X ⟶ Y) (g : Y ⟶ T) :
    (pull f T).obj (named g) = named (f ≫ g) := named_pre _ _

theorem Acts.before (a : Acts p α) (i : K ⟶ X) (g : Y ⟶ T) :
    Represents ((pull i T).map (α.app (named g)))
      (directed ((Δ[1] ◁ i ≫ p) ≫ g)) := by
  rw [Category.assoc,← directed_restrict]
  exact (a g).map ((pre i).app T)

theorem Acts.after (a : Acts p α) (j : Y ⟶ Z) (g : Z ⟶ T) :
    Represents (α.app ((pull j T).obj (named g))) (directed ((p ≫ j) ≫ g)) := by
  rw [pull_named,Category.assoc]
  exact a _

theorem Acts.apply_iso [T.Quasicategory] (a : Acts p α) (g : Y ⟶ T)
    (h : Good (p ≫ g)) : IsIso (α.app (named g)) :=
  (a g).isIso.mpr ((good_iff _).mp h)

theorem Acts.map_iso [T.Quasicategory] (a : Acts p α) (i : K ⟶ X) (g : Y ⟶ T)
    (h : Good ((Δ[1] ◁ i ≫ p) ≫ g)) : IsIso ((pull i T).map (α.app (named g))) :=
  (a.before i g).isIso.mpr ((good_iff _).mp h)

end
end WeakUnits.Geometry.Joyal.Flow
