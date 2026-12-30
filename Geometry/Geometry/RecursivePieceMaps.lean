module
public import Geometry.RecursiveHomPullback

@[expose] public section

/-! # The action of natural transformations on the tuple pullbacks -/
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
namespace Ends
open Spine
variable (h : Inner A) (t : Tuple (expand A) m)
variable (k : Inner B) (f : A ⟶ B)

def transform (h : Inner A) (k : Inner B) (f : A ⟶ B) : nested h ⟶ nested k where
  app p := homMk (((layers n).map f).app p)
  naturality _ _ a := ObjectProperty.hom_ext _ (((layers n).map f).naturality a)

def image (f : A ⟶ B) (t : Tuple (expand A) m) : Tuple (expand B) m :=
  fun i => (expandMap f).app (t i)

def mapPiece (h : Inner A) (k : Inner B) (f : A ⟶ B) (t : Tuple (expand A) m) :
    piece h t ⟶ piece k (image f t) :=
  homMk (onZero (fibreNat (expandMap f) t))

theorem component :
    mapPiece h k f t ≫ includePiece k (image f t) =
      includePiece h t ≫ (transform h k f).app (op ⦋m⦌) := rfl

theorem compatible :
    (includePiece h t ≫ (transform h k f).app (op ⦋m⦌)) ≫ endpoints k m =
    erase (piece h t) ≫ named k (image f t) := by
  rw [← component,Category.assoc,square,← Category.assoc]
  exact congrArg (· ≫ named k (image f t)) ((terminal n).hom_ext _ _)

def restrictMap (h : Inner A) (k : Inner B) (f : A ⟶ B) (t : Tuple (expand A) m) :
    piece h t ⟶ piece k (image f t) :=
  (pullback k (image f t)).lift _ _ (compatible h t k f)

theorem canonical : restrictMap h k f t = mapPiece h k f t := by
  apply cancel k (image f t)
  rw [component]
  exact (pullback k (image f t)).lift_fst _ _ _

theorem detects :
    maps n (restrictMap h k f t).hom ↔ DK (fibreNat (expandMap f) t) := by
  rw [canonical]
  exact zero_detects ((tuples_iff _).mpr (h.atTuple t))
    ((tuples_iff _).mpr (k.atTuple (image f t))) _

end Ends
end
end WeakUnits.Geometry.Multi.Iteration
