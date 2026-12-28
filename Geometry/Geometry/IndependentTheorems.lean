module
public import Geometry.IndependentComparison
public import Geometry.QuasiMappingResults
public import Geometry.TerminalWalkingPoint

@[expose] public section

/-! # The main equivalences for arbitrary quasicategorical localizations -/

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
open Rectangular (MappingSpace Maps rowVertices diagonalVertices fromHorizontal
  throughDiagonal includeMaps nextTuple sendMaps sendDiagonal)

open SimplicialHo (Related Pair Categorical)
open Joyal.Marked (IsLocalization)
variable {i : original C ⟶ X} {j : original D ⟶ Y} {p : X ⟶ Y} {q : Y ⟶ X}

namespace Wreath

theorem theorem_1_2_independent :
    Independent Theta.Direct.forward Theta.Direct.backward :=
  comparison.in_models

theorem theta_grid_independent (n : ℕ) :
    ∃ (F : RelFun (Theta.Direct.spaces n) (Theta.Positive.Rect.Direct.models n))
      (G : RelFun (Theta.Positive.Rect.Direct.models n) (Theta.Direct.spaces n)),
      Tamsamani.DetectsWeak F ∧ Tamsamani.DetectsWeak G ∧ Independent F G := by
  obtain ⟨F,G,a,b,d,_⟩ := theta_grid n
  exact ⟨F,G,a,b,d.in_models⟩

end Wreath

namespace Intrinsic
open Cells.Native.CellModel

theorem theorem_1_2_independent :
    Independent Cells.Native.CellModel.realization fromTheta :=
  theta.in_models

theorem folded_independent :
    Independent Cells.Native.CellModel.folded fromFolded :=
  fourfold.in_models

theorem corollary_15_2_independent : Independent toSets fromSets :=
  tamsamani.in_models

open scoped WeakUnits.Geometry.Terminal in
theorem change_independent (n : ℕ) [Cells.Native.J.UpToFour n] :
    Independent (toGlobular (n := n)) ofGlobular :=
  (change n).in_models

end Intrinsic

open Multi Multi.Global

theorem proposition_15_1_independent (n : ℕ) :
    Independent (Multi.Global.forward n) (Multi.D n) :=
  (Multi.Global.proposition_15_1 n).in_models

theorem corollary_15_2_independent :
    Independent ((Multi.realize 4).follow (Multi.D 4))
      ((Multi.Global.forward 4).follow Multi.choose) :=
  Multi.Global.corollary_15_2.in_models

end
end WeakUnits.Geometry.Localization
