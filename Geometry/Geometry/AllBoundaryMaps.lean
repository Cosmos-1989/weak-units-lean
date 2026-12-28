module
public import Geometry.BoundaryClassMaps
public import Geometry.GeometricPasting
public import WeakUnits.LabelSquareDetection

@[expose] public section

/-! # Testing continuous maps over the original boundaries in all dimensions -/

namespace WeakUnits.Geometry.RecognitionTest
open CategoryTheory Opposite
open scoped Simplicial
open Theta Theta.Site Theta.Positive ComponentsOfSpace
open Cells Cells.Native Cells.Native.Recognition
open Tower.Coord (name read equivalent)
open Labels.Joint (individual)
open Outer (CompleteSegal)
open Rect.Multi (Top)
noncomputable section
variable {B : Type} {n d w : ℕ} {S : Signature B d w}
open Tower.Coord (head)
namespace LabelMap
variable {D : Type} {T : Signature D d w} {f : FaceMap S T}

abbrev Test := ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y], C(X,Y) → Prop

def onComponents : Test := fun f => Function.Bijective (Based.components f)

def equivalence : Test := fun {X Y} _ _ f => ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f

/-- Apply the same test to the map on objects, to every map on
simultaneous fibres, and recursively to the maps on hom objects. -/
def AllMaps (P : Test) {B D : Type} {d n w : ℕ} {S : Signature B d w} {T : Signature D d w}
    {f : FaceMap S T} {U : Tower w S n} {V : Tower w T n} {p : Tower.Strict f U V}
    {Y : B → Pre (theta n)} {Z : D → Pre (theta n)} {q : Recognition.Family U Y}
    {r : Recognition.Family V Z} (g : LabelSquare p q r) : Prop :=
  match B, D, d, n, S, T, f, U, V, p, Y, Z, q, r, g with
  | _, _, _, _, _, _, _, _, _, .last _, _, _, _, _, e => ∀ a, P (atPoint e a)
  | _, _, _, _, _, _, _, _, _, .step _ _, _, _, _, _, e =>
    (∀ a, P (atPoint e a)) ∧ (∀ b, P (onFibre e b)) ∧ AllMaps P e.next

variable {U : Tower w S n} {V : Tower w T n} {p : Tower.Strict f U V}
    {Y : B → Pre (theta n)} {Z : D → Pre (theta n)} {q : Recognition.Family U Y}
    {r : Recognition.Family V Z} (g : LabelSquare p q r)

theorem implies {P Q : Test}
    (h : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)), P f → Q f)
    (k : AllMaps P g) : AllMaps Q g := by
  induction p with
  | last => exact fun a => h _ (k a)
  | step l p ih => exact ⟨fun a => h _ (k.1 a),fun b => h _ (k.2.1 b),ih g.next k.2.2⟩

theorem components_of_equivalence (h : AllMaps equivalence g) : AllMaps onComponents g := by
  refine implies g ?_ h
  rintro X Y _ _ f ⟨e,rfl⟩
  exact (Based.componentIso e).bijective

theorem root {P : Test} (h : AllMaps P g) (a : B) : P (atPoint g a) := by
  cases p with
  | last => exact h a
  | step => exact h.1 a

end LabelMap
end
end WeakUnits.Geometry.RecognitionTest
