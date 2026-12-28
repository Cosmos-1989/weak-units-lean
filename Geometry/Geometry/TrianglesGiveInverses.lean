module
public import Geometry.ComparisonOverTarget

@[expose] public section

/-! # Deriving the two inverse identities solely from the common target -/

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

theorem cancel_post_equivalence [X.Quasicategory] [K.Quasicategory] {r : X ⟶ K}
    {f g : X ⟶ X} (d : Categorical r) (u : Related (f ≫ r) (g ≫ r)) : Related f g := by
  apply (Joyal.equivalent_vertices f g).mp
  apply (Joyal.Image.linked_iff (d.onSources X) _ _).mp
  rw [Joyal.vertices_post, Joyal.vertices_post]
  exact (Joyal.equivalent_vertices _ _).mpr u

theorem triangle_unit [X.Quasicategory] [K.Quasicategory] {r : X ⟶ K} {s : Y ⟶ K}
    (h : Categorical r) (l : Related r (p ≫ s)) (d : Related s (q ≫ r)) :
    Related (𝟙 X) (p ≫ q) := by
  apply cancel_post_equivalence h
  rw [Category.id_comp,Category.assoc]
  exact l.trans (Joyal.related_pre d p)

theorem OverTarget.pair (d : OverTarget F G c t)
    (a : IsLocalization (marked C) i) (b : IsLocalization (marked D) j)
    (v : OverFunctor F i j p) (w : OverFunctor G j i q) : Pair p q := by
  let _ := a.target
  let _ := b.target
  let _ := d.left.target
  obtain ⟨⟨r,_,l⟩,⟨s,_,k⟩,_⟩ := d.comparisons a b
  obtain ⟨h,g,u,m⟩ := d.triangles a b l k v w
  exact ⟨⟨triangle_unit h u m,triangle_unit g m u⟩,a.target,b.target⟩

theorem OverTarget.independent (d : OverTarget F G c t) : Independent F G := by
  intro X Y i j a b
  refine ⟨extensions F a b, extensions G b a,?_⟩
  intro p q u v
  have h := d.pair a b u v
  exact ⟨h, Rectangular.diagram_pair h⟩

end
end WeakUnits.Geometry.Localization
