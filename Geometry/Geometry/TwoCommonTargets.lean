module
public import Geometry.IteratedCommonModels

@[expose] public section

/-! # Identifying two common targets simultaneously under both original nerves -/
namespace WeakUnits.Geometry.Localization.Wreath.Successive
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun DiagramInverses Zigzag)
open Theta.Direct (spaces space_laws space_ids backward UniversalRealization)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Multi.Iteration.Iterated.Level
open scoped WeakUnits.Geometry.Sites.Presented WeakUnits.Geometry.Multi.Global
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open Multi.Iteration.Iterated (Level stages)
open Sites.Presented (thetaInclusion allTheta)
open Multi.Global (gridInclusion allComplete)
open SimplicialHo (Related)
open Cells
open Joyal.Marked (IsLocalization)
open Theta.Direct.Grid
open Tamsamani.Recursive.Essential (tupleSets)
open Tuples (Results results)
variable {n : ℕ}
variable {C D : Relative.{1,0}} {F : RelFun C D} {G : RelFun D C}
    {X Y : SSet.{1}} {c : original C ⟶ X} {d : original C ⟶ Y}
    {s : original D ⟶ X} {t : original D ⟶ Y} {p : X ⟶ Y} {q : Y ⟶ X}

theorem round_trip (a : IsLocalization (marked C) c)
    (u : Related (c ≫ p) d) (v : Related (d ≫ q) c) :
    Related (𝟙 X) (p ≫ q) := by
  let _ := a.target
  apply a.uniqueness
  have w := Joyal.related_post u q
  rw [Category.assoc] at w
  rw [Category.comp_id]
  exact (w.trans v).symm

theorem other_nerve (a : OverTarget F G c s) (b : OverTarget F G d t)
    (u : Related (c ≫ p) d) : Related (s ≫ p) t := by
  let _ := b.left.target
  have e := Joyal.related_post a.backward p
  rw [Category.assoc] at e
  exact (e.trans (Joyal.related_pre u (originalMap G))).trans b.backward.symm

theorem both_targets (a : OverTarget F G c s) (b : OverTarget F G d t) :
    ∃ (p : X ⟶ Y) (q : Y ⟶ X), SimplicialHo.Pair p q ∧
      Related (c ≫ p) d ∧ Related (s ≫ p) t ∧
      Related (d ≫ q) c ∧ Related (t ≫ q) s := by
  obtain ⟨p,_,u⟩ := target_equivalence a.left b.left
  obtain ⟨q,_,v⟩ := target_equivalence b.left a.left
  exact ⟨p,q,⟨⟨round_trip a.left u v,round_trip b.left v u⟩,a.left.target,b.left.target⟩,
    u,other_nerve a b u,v,other_nerve b a v⟩

end
end WeakUnits.Geometry.Localization.Wreath.Successive
