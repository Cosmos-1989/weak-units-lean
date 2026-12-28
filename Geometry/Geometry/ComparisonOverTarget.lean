module
public import Geometry.CommonTargetTriangle

@[expose] public section

/-! # Compatibility with every equivalence from either localization to the common target -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {m n k : ℕ}
open Rezk.Kan hiding pre post
variable {X Y Z : SSet.{1}}
variable {F : RelFun C D} {G : RelFun D C}
open SegalFibre (Detected)
open Tamsamani
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi

open SimplicialHo (Related Pair Categorical)
open Joyal.Marked (IsLocalization)
variable {i : original C ⟶ X} {j : original D ⟶ Y} {p : X ⟶ Y} {q : Y ⟶ X}
open Joyal.Image (Range Linked into incl Onto)
open Joyal (full fullLift)
open Cells.Native
variable {P : Base D → Prop}

variable {K T : SSet.{1}} {c : original C ⟶ K} {t : original D ⟶ K}

structure OverTarget (F : RelFun C D) (G : RelFun D C)
    (c : original C ⟶ K) (t : original D ⟶ K) : Prop where
  left : IsLocalization (marked C) c
  right : IsLocalization (marked D) t
  forward : Related c (originalMap F ≫ t)
  backward : Related t (originalMap G ≫ c)

theorem target_equivalence (a : IsLocalization (marked C) i)
    (b : IsLocalization (marked C) c) :
    ∃ r : X ⟶ K, Categorical r ∧ Related (i ≫ r) c := by
  let _ := b.target
  obtain ⟨r,e⟩ := a.factor b.arrows
  exact ⟨r,(a.triangle e).mpr b,e⟩

theorem OverTarget.comparisons (d : OverTarget F G c t)
    (a : IsLocalization (marked C) i) (b : IsLocalization (marked D) j) :
    (∃ r : X ⟶ K, Categorical r ∧ Related (i ≫ r) c) ∧
    (∃ s : Y ⟶ K, Categorical s ∧ Related (j ≫ s) t) ∧
    Extensions F i j ∧ Extensions G j i :=
  ⟨target_equivalence a d.left, target_equivalence b d.right, extensions F a b, extensions G b a⟩

/-- Agreement of both triangles for all choices of equivalences with the
common model and all lifts of the two specified relative functors. -/
theorem OverTarget.triangles (d : OverTarget F G c t)
    (a : IsLocalization (marked C) i) (b : IsLocalization (marked D) j)
    {r : X ⟶ K} {s : Y ⟶ K}
    (l : Related (i ≫ r) c) (k : Related (j ≫ s) t)
    (v : OverFunctor F i j p) (w : OverFunctor G j i q) :
    Categorical r ∧ Categorical s ∧ Related r (p ≫ s) ∧ Related s (q ≫ r) := by
  let _ := d.left.target
  exact ⟨(a.triangle l).mpr d.left, (b.triangle k).mpr d.right,
    compatible_triangle a d.forward v l k, compatible_triangle b d.backward w k l⟩

end
end WeakUnits.Geometry.Localization
