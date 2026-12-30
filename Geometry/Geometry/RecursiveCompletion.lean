module
public import Geometry.RecursiveCoordinates
public import Geometry.FullGridTarget
public import Geometry.GridModelCorollary

@[expose] public section

/-! # The actual inclusion of recursive objects followed by unrestricted completion -/
namespace WeakUnits.Geometry.Multi.Iteration
open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod
open Tamsamani Tamsamani.Recursive Tamsamani.Recursive.Essential
noncomputable section
variable {n m : ℕ}
open Tamsamani.Transfer CategoryTheory.Limits
open ObjectProperty (homMk)
variable {A B : Rows (n+1)}
variable {C : Type 1} [Category.{0} C]
namespace RecursiveModel
open Ordinary (Relative RelFun DiagramInverses)
open Rezk.Kan (RelativeIso)
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi
open scoped WeakUnits.Geometry.Terminal WeakUnits.Geometry.Localization.Intrinsic
open scoped WeakUnits.Geometry.Sites.Presented
open WeakUnits.Geometry.Localization (Comparison compared LocalizedComparison Independent
  quasi inducedQuasi)
open Cells.Native

scoped instance (n : ℕ) : (Categories.weak (category n)).IsMultiplicative :=
  Strings.multiplicative (laws n) (ids n)

def inclusion (n : ℕ) : Categories.Base (category n) ⥤ Sets n :=
  Categories.functor (asGrid n).toFun ⋙ forgetSets n

def realize (n : ℕ) : RelFun (category n) (complete n) :=
  (asGrid n).follow (Global.forward n)

def components (n : ℕ) : RelFun (complete n) (category n) :=
  (Multi.D n).follow (readGrid n)

theorem factorization (n : ℕ) :
    Categories.functor (realize n).toFun ⋙ forgetSpaces n =
      inclusion n ⋙ Multi.j n ⋙ Global.reflect (Global.unrestricted n) :=
  congrArg (fun a => Categories.functor (asGrid n).toFun ⋙ a) (Global.factorization n)

theorem detects_completion (n : ℕ) : DetectsWeak (realize n) :=
  comp_detects (detects_grid n) (Global.detects n)

theorem detects_components (n : ℕ) : DetectsWeak (components n) :=
  comp_detects (D_detects n) (detects_read n)

theorem inverses (n : ℕ) : DiagramInverses (realize n) (components n) :=
  (diagrams n).comp (Global.inverse n)

theorem comparison (n : ℕ) : Comparison (realize n) (components n) :=
  compared (Strings.both ((inverses n).localize_both (laws n) (complete_laws n)
    (ids n) (complete_ids n)))

end RecursiveModel
end
end WeakUnits.Geometry.Multi.Iteration
