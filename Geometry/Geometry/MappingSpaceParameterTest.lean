module
public import Geometry.ConstantMappingComponents
public import Geometry.AbsoluteDiagramExtension

@[expose] public section

/-! # From constant-diagram tests to equivalences of the original mapping spaces -/
namespace WeakUnits.Geometry.Rectangular.Parameters
open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open SimplicialHo (diagrams named pointIn)
open Joyal (vertices point_name)
variable {K X Y P Q : SSet.{1}} {m : ℕ} {x : Vertices X m} {y : Vertices Y m}
open Bisimplicial.SegalFibre (Detected of_homotopy)
open Joyal.Flow (push)

variable (f : X ⟶ Y) (a b : X _⦋0⦌)

/-- Test only maps between constant diagrams. -/
def ConstantTest (K : SSet.{1}) : Prop :=
  Function.Bijective ((push K f).map
    (X := named (SSet.const (X := K) (Y := X) a))
    (Y := named (SSet.const (X := K) (Y := X) b)))

variable [X.Quasicategory] [Y.Quasicategory]

theorem constant_test (K : SSet.{1}) (h : ConstantTest f a b K) :
    Function.Bijective (SSet.mapπ₀ ((ihom K).map (onPair f a b))) := by
  have := SimplicialHo.diagrams_quasi K X
  have := SimplicialHo.diagrams_quasi K Y
  let u := constant (X := X) K a
  let v := constant (X := X) K b
  have k := on_classes ((ihom K).map f) u v h
  have t : pairVertices (X := diagrams K Y)
      (((ihom K).map f).app _ u) (((ihom K).map f).app _ v) =
      tuple K (pairVertices (X := Y) (f.app _ a) (f.app _ b)) := by
    unfold u v
    rw [const_image,const_image,const_pair]
  exact detect_family f (pair_images f a b) (const_pair K a b) t
    (pair_images ((ihom K).map f) u v) k

theorem two_tests (l : ConstantTest f a b (MappingSpace X a b))
    (r : ConstantTest f a b (MappingSpace Y (f.app _ a) (f.app _ b))) :
    Detected (onPair f a b) :=
  of_homotopy (homotopy_equivalence _ (constant_test f a b _ l).1
    (constant_test f a b _ r).2)

theorem detected (h : ∀ K : SSet.{1}, ConstantTest f a b K) :
    Detected (onPair f a b) :=
  two_tests f a b (h _) (h _)

end
end WeakUnits.Geometry.Rectangular.Parameters
