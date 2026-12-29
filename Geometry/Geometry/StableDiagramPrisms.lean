module
public import Geometry.DiagramHomotopyExtension
public import Geometry.StrictDiagramSpan
public import WeakUnits.NaturalFourTheorem

@[expose] public section

/-! # Relative homotopy extension for the actual diagram and every family of terms -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}
namespace Families
open Theta.Positive.PureSite Theta.Positive.PureSite.Extension
open Theta.Indexed (Action Parts StrictAction Span Preserves₁ Preserves₂ Preserves₃ Sides)
open Theta.Indexed.Action (Factors)
open Cells Cells.Native Cells.Native.Levels Cells.Native.FreeSource Cells.Native.Diagram
open Cells.Plane Cells.Plane.Comparison
variable {T : J ⥤ Pure} {Z : Source (Index J) (siteCat 4)}
variable {n : Nat} {N : J → System initial.{0} (site n)} {E : J → Type}
    (L : ∀ a, Alphabet (N a) (E a))
    (M : Action (Index J) (fun a => Cells.Native.Diagram.pureNerve (N a)) (fun a => (L a).core))
    (H : Rise M.total Z)

structure Stable (e : Fin 2 → (nerve Z ⟶ T)) : Prop where
  whole : Extends (along (seeds (J := Index J) L M H).inclusion) e
  family : ∀ A : Factors (J := Index J) L M,
    Extends (along ((seeds (J := Index J) L M H).inclusionInto (expanded (J := Index J) L M H A) (contains (J := Index J) L M H A)))
      (fun j => along (expanded (J := Index J) L M H A).inclusion ≫ e j)
  between : ∀ (A D : Factors (J := Index J) L M)
    (i : ∀ a, Below ((expanded (J := Index J) L M H A).part a) ((expanded (J := Index J) L M H D).part a)),
    Extends (along ((expanded (J := Index J) L M H A).inclusionInto (expanded (J := Index J) L M H D) i))
      (fun j => along (expanded (J := Index J) L M H D).inclusion ≫ e j)
  finish : ∀ A : Factors (J := Index J) L M, Extends (along (expanded (J := Index J) L M H A).inclusion) e

theorem empty_part (h : EmptyAt (discreteData Z)) (A : Parts Z) :
    EmptyAt (discreteData A.source) :=
  fun a k t => h a k t.val

theorem stable (h : EmptyAt (discreteData Z)) (e : Fin 2 → (Mapping Z T) _⦋0⦌)
    (w : Natural L M H (R := extend T) e) : Stable L M H (fun j => endpoint h (e j)) := by
  have eq (A : Parts Z) :
      (fun j => along A.inclusion ≫ endpoint h (e j)) =
        (fun j => endpoint (empty_part h A) (T := T)
          ((Theta.Indexed.project A.inclusion (extend T)).app (e j))) :=
    funext (along_end (empty_part h A) h A.inclusion e)
  refine ⟨realize (empty_part h _) h _ e w.whole,?_,?_,?_⟩
  · intro A
    rw [eq]
    exact realize (empty_part h _) (empty_part h _) _ _ (w.family A)
  · intro A D i
    rw [eq]
    exact realize (empty_part h _) (empty_part h _) _ _ (w.between A D i)
  exact fun A => realize (empty_part h _) h _ e (w.finish A)

end Families
end
end WeakUnits.Geometry.Sites.Diagrams
