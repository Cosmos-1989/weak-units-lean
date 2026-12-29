module
public import Geometry.TransportByComponents

@[expose] public section

/-! # A simultaneous path of the tuple sections from componentwise paths of objects -/
namespace WeakUnits.Geometry.Sites.InnerTuples
open CategoryTheory Opposite Limits HomotopicalAlgebra
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive Theta.Positive.Rect
open Presented (fibrantDiagrams)
variable {I : Theta.Cat}
namespace ObjectPaths
open Prolong.Full.InnerIndex (lane)
open Pasting.Arc (atEnd)
variable {m : ℕ} (Y : Full (delta I)) (a b : Tuple.Points (read Y) m)

abbrev objects := (read Y).obj (0,I.pt)

def segment (K : Pre I) (z : (objects Y).obj 1) :
    Transform (K.tensor (Pasting.simplex 1)) (lane (read Y) 0) where
  val x :=
    { app s := ((lane (read Y) 0).act (I.last x)).app ((objects Y).act s.2 z)
      natural u s :=
        (congrArg ((lane (read Y) 0).act (I.last x)).app
          ((objects Y).comp u s.2 z).symm).trans
            (((lane (read Y) 0).act (I.last x)).natural u _) }
  natural := by
    intro x y n f t
    exact (((lane (read Y) 0).comp f (I.last y) ((objects Y).act t.2 z)).trans
      (congrArg (fun v => ((lane (read Y) 0).act (x := x) (y := I.pt) v).app
        ((objects Y).act t.2 z)) (I.unique _))).symm

def sections (s : Fin (m+1) → (objects Y).obj 1) :
    Vertical.cylinder (⊤_ (Full I)) ⟶ vertices Y m :=
  Pi.lift fun j => maps _ _ (segment Y _ (s j))

theorem at_end (s : Fin (m+1) → (objects Y).obj 1) (i : Fin 2)
    (e : ∀ j, atEnd (s j) i = a j) :
    Vertical.endpoint _ i ≫ sections Y s = tuplePoint Y a := by
  apply Pi.hom_ext
  intro j
  rw [Category.assoc,coordinate]
  unfold sections
  rw [Pi.lift_comp_π]
  apply read_injective
  apply Transform.ext
  intro x n t
  change ((lane (read Y) 0).act (I.last x)).app
    ((objects Y).act (Pasting.Cylinder.const i n) (s j)) =
    ((read Y).obj (0,x)).constant (Tuple.entry (read Y) x (a j)) n
  rw [← e j]
  exact (congrArg ((lane (read Y) 0).act (I.last x)).app
    ((objects Y).comp (Pasting.Arrow.drop n) (Pasting.Cylinder.const i 0) (s j)).symm).trans
    (((lane (read Y) 0).act (I.last x)).natural (Pasting.Arrow.drop n) _)

theorem same_tuple (h : Fibrant Y)
    (e : ∀ j, (objects Y).cls (a j) = (objects Y).cls (b j)) :
    component (tuplePoint Y a) = component (tuplePoint Y b) := by
  have k : Pasting.KanObject (objects Y) :=
    Theta.Site.object_kan ((fibrant_iff _).mp h) (0,I.pt)
  choose s l r using fun j => Theta.Indexed.Stage₀.connected k (e j)
  rw [← at_end Y a s 0 l,← at_end Y b s 1 r]
  exact congrArg (SSet.mapπ₀ (post _ (sections Y s)))
    (Vertical.ends (project I) (Vertical.projects I) _)

end ObjectPaths
end
end WeakUnits.Geometry.Sites.InnerTuples
