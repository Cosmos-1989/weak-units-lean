module
public import Geometry.AbsoluteDiagramExtension

@[expose] public section

/-! # Strict homotopical factors are absolute right extensions -/
namespace WeakUnits.Geometry.Joyal.Flow
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
variable {X Y Z T : SSet.{1}} {W : X _⦋1⦌ → Prop} {i : X ⟶ Y}
open SimplicialHo
open SSet.HomotopyCategory (homMk)
open Joyal.Prism (atPoint endAt Good)
open Joyal.Marked (IsLocalization Inverts)
variable {a : (diagrams X Z).HomotopyCategory} {b : (diagrams Y Z).HomotopyCategory}

def backward (i : X ⟶ Y) (α : (pull i Z).obj b ⟶ a) (t : Z ⟶ T) :
    (pull i T).obj ((push Y t).obj b) ⟶ (push X t).obj a :=
  (exchange i t).inv.app b ≫ (push X t).map α

/-- Absolute right extension along a simplicial localization, tested on all
classes of homotopy-coherent transformations after every postcomposition. -/
def AbsoluteRight (i : X ⟶ Y) (α : (pull i Z).obj b ⟶ a) : Prop :=
  ∀ (T : SSet.{1}) [T.Quasicategory] (t : Z ⟶ T)
    (c : (diagrams Y T).HomotopyCategory),
    Function.Bijective (fun p : c ⟶ (push Y t).obj b => (pull i T).map p ≫ backward i α t)

theorem absolute_right (l : IsLocalization W i) (α : (pull i Z).obj b ⟶ a)
    [IsIso α] : AbsoluteRight i α := by
  intro T _ t c
  obtain ⟨_,_⟩ := full_pull l T
  let f := Functor.FullyFaithful.ofFullyFaithful (pull i T)
  have : IsIso (backward i α t) := by unfold backward; infer_instance
  exact (Iso.homToEquiv (asIso (backward i α t))).bijective.comp
    (f.map_bijective c ((push Y t).obj b))

/-- A strict factor of a homotopical diagram computes its left derived
diagram without a resolution. -/
def strictComparison {a : X ⟶ Z} {b : Y ⟶ Z} (e : i ≫ b = a) :
    (pull i Z).obj (named b) ⟶ named a :=
  eqToHom ((named_pre i b).trans (congrArg named e))

theorem absolute_strict (l : IsLocalization W i) {a : X ⟶ Z} {b : Y ⟶ Z}
    (e : i ≫ b = a) : AbsoluteRight i (strictComparison e) := by
  unfold strictComparison
  apply absolute_right l

end
end WeakUnits.Geometry.Joyal.Flow
