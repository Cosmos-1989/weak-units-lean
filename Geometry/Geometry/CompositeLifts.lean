module
public import Geometry.ArbitraryChanges

@[expose] public section

/-! # Commutativity of comparison triangles for any prescribed lifts -/

namespace WeakUnits.Geometry.Localization.Changes
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
open SimplicialHo (Related)
open Joyal.Prism (atPoint endAt Good)
open Ordinary (Relative RelFun Zigzag)
noncomputable section
variable {C D E : Relative.{1,0}} {F G : RelFun C D}
open Joyal.Marked (IsLocalization)
variable {X Y Z : SSet.{1}}
  {i : original C ⟶ X} {j : original D ⟶ Y} {k : original E ⟶ Z}

variable {P : RelFun C D} {Q : RelFun D E} {H : RelFun C E}

theorem compose {p : X ⟶ Y} {q : Y ⟶ Z}
    (a : OverFunctor P i j p) (b : OverFunctor Q j k q)
    (l : IsLocalization (marked E) k) : OverFunctor (P.follow Q) i k (p ≫ q) := by
  let _ := l.target
  have c := Joyal.related_post a q
  have d := Joyal.related_pre b (originalMap P)
  rw [Category.assoc,Category.assoc] at c
  rw [← Category.assoc (originalMap P) (originalMap Q)] at d
  exact c.trans d

/-- The two composites can be formed after independently choosing all
three localizations and all the induced functors. -/
theorem triangle (h : Zigzag H (P.follow Q))
    (a : IsLocalization (marked C) i) (b : IsLocalization (marked E) k)
    {p : X ⟶ Y} {q : Y ⟶ Z} {r : X ⟶ Z}
    (t : OverFunctor P i j p) (u : OverFunctor Q j k q) (v : OverFunctor H i k r) :
    Related r (p ≫ q) :=
  over h a b v (compose t u b)

section
variable {L M N : Type*} [Category* L] [Category* M] [Category* N]
    (l : Base C ⥤ L) (m : Base D ⥤ M) (n : Base E ⥤ N)
    [l.IsLocalization (weak C)] [n.IsLocalization (weak E)]
open CategoryTheory.Functor (associator isoWhiskerLeft isoWhiskerRight)

theorem ordinary_triangle (h : Zigzag H (P.follow Q))
    {p : L ⥤ M} {q : M ⥤ N} {r : L ⥤ N}
    (t : (localizer P).functor ⋙ m ≅ l ⋙ p)
    (u : (localizer Q).functor ⋙ n ≅ m ⋙ q)
    (v : (localizer H).functor ⋙ n ≅ l ⋙ r) : Nonempty (r ≅ p ⋙ q) := by
  apply liftIso l n h _ _ v
  exact associator (localizer P).functor (localizer Q).functor n ≪≫
    isoWhiskerLeft _ u ≪≫ (associator _ _ _).symm ≪≫ isoWhiskerRight t _ ≪≫
    associator _ _ _
end

end
end WeakUnits.Geometry.Localization.Changes
