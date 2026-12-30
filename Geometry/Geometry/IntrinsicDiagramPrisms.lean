module
public import Geometry.FullNaturalTheorem
public import Geometry.NaturalMovingExtension
public import WeakUnits.IntrinsicNaturalTheorem

@[expose] public section

/-! # Extension spaces on the given stable subdiagrams in the ordinary functor category -/
namespace WeakUnits.Geometry.Sites.Diagrams.Families.Universal
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.PureSite
open Theta.Indexed (Source Parts StrictAction Sides)
open Theta.Indexed.Computads Theta.Indexed.CellLevel
open Theta.Positive.PureSite.Extension
open Cells Cells.Native Cells.Native.Levels
variable {J : Type} [Category.{0} J] {T : J ⥤ Pure} {Z : Source (Index J) (siteCat 4)}

variable (D : TestDiagram Z)

structure Stable (e : Fin 2 → (nerve Z ⟶ T)) : Prop where
  whole : Extends (along D.core.inclusion) e
  finish : ∀ {S}, D.allowed S → Extends (along S.inclusion) e
  between : ∀ {S W}, D.allowed S → D.allowed W → ∀ i : ∀ a, Below (S.part a) (W.part a),
    Extends (along (S.inclusionInto W i)) (fun j => along W.inclusion ≫ e j)
  moving : Varying (along D.core.inclusion) e
  moving_finish : ∀ {S}, D.allowed S → Varying (along S.inclusion) e
  moving_between : ∀ {S W}, D.allowed S → D.allowed W → ∀ i : ∀ a, Below (S.part a) (W.part a),
    Varying (along (S.inclusionInto W i)) (fun j => along W.inclusion ≫ e j)

theorem stable (h : EmptyAt (discreteData Z)) (e : Fin 2 → (Mapping Z T) _⦋0⦌)
    (w : D.Natural (R := extend T) e) : Stable D (fun j => endpoint h (e j)) := by
  have eq (W : Parts Z) : (fun j => along W.inclusion ≫ endpoint h (e j)) =
      (fun j => endpoint (empty_part h W) (T := T)
        ((Theta.Indexed.project W.inclusion (extend T)).app (e j))) :=
    funext (along_end (empty_part h W) h W.inclusion e)
  refine ⟨realize (empty_part h _) h _ e w.whole,
    fun s => realize (empty_part h _) h _ e (w.finish s),?_,
    varying (empty_part h _) h _ e w.whole,
    fun s => varying (empty_part h _) h _ e (w.finish s),?_⟩
  · intro S W s t i
    rw [eq W]
    exact realize (empty_part h _) (empty_part h _) _ _ (w.between s t i)
  intro S W s t i
  rw [eq W]
  exact varying (empty_part h _) (empty_part h _) _ _ (w.between s t i)

theorem family {S : Parts Z} (s : D.allowed S) {e : Fin 2 → (nerve Z ⟶ T)}
    (h : Stable D e) :
    Extends (along (D.core.inclusionInto S (D.sub s))) (fun j => along S.inclusion ≫ e j) :=
  h.between D.first s (D.sub s)

theorem moving_family {S : Parts Z} (s : D.allowed S) {e : Fin 2 → (nerve Z ⟶ T)}
    (h : Stable D e) :
    Varying (along (D.core.inclusionInto S (D.sub s))) (fun j => along S.inclusion ≫ e j) :=
  h.moving_between D.first s (D.sub s)

end
end WeakUnits.Geometry.Sites.Diagrams.Families.Universal
