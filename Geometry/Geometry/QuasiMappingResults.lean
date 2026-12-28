module
public import Geometry.QuasiLocalComparison
public import Geometry.IntrinsicLocalization
public import Geometry.DirectThetaPresentation
public import Geometry.MappingResults

@[expose] public section

/-! # Full mapping-space comparisons for Theorem 1.2 and Section 15 -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {m n k : ℕ}
open Rezk.Kan hiding pre post
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
variable {F : RelFun C D} {G : RelFun D C}
open SegalFibre (Detected)
open Tamsamani
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open Rectangular (MappingSpace Maps rowVertices diagonalVertices fromHorizontal
  throughDiagonal includeMaps nextTuple sendMaps sendDiagonal)

namespace Wreath

theorem theorem_1_2_spaces :
    FullOnSpaces Theta.Direct.forward ∧ FullOnSpaces Theta.Direct.backward :=
  comparison.fullOnSpaces

end Wreath

namespace Intrinsic
open Cells.Native.CellModel

theorem theorem_1_2_spaces :
    FullOnSpaces Cells.Native.CellModel.realization ∧ FullOnSpaces fromTheta :=
  theta.fullOnSpaces

theorem folded_spaces :
    FullOnSpaces Cells.Native.CellModel.folded ∧ FullOnSpaces fromFolded :=
  fourfold.fullOnSpaces

theorem corollary_15_2_spaces : FullOnSpaces toSets ∧ FullOnSpaces fromSets :=
  tamsamani.fullOnSpaces

end Intrinsic

open Multi Multi.Global

theorem proposition_15_1_spaces (n : ℕ) :
    FullOnSpaces (Multi.Global.forward n) ∧ FullOnSpaces (Multi.D n) :=
  (Multi.Global.proposition_15_1 n).fullOnSpaces

theorem corollary_15_2_spaces :
    FullOnSpaces ((Multi.realize 4).follow (Multi.D 4)) ∧
    FullOnSpaces ((Multi.Global.forward 4).follow Multi.choose) :=
  Multi.Global.corollary_15_2.fullOnSpaces

end
end WeakUnits.Geometry.Localization
