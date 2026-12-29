module
public import WeakUnits.TransferInternalCells

@[expose] public section

/-! # The three adjoining properties using cells of a strict three-category -/
namespace WeakUnits.StrictTower.Globes
open Theta Theta.Site
noncomputable section
variable {V : Cartesian} {n k : Nat} {X Y Z : V.Obj} {x y z : (theta n).Obj}

open Theta.Collapse.Wreath Theta.Strings
variable {D : Description V n} {F G : Family V}

open Rewriting.Computad
open StrictTower.Computad

variable {O E I J : Type} {A B C : Three.Obj}

def first : FaceData test faces₁ (cells 3 0) (cells 3 1) (side 3 0) :=
  ⟨(globular 3 0).coordinates,(globular 3 1).coordinates,first_side⟩

def second : FaceData test faces₂ (cells 3 1) (cells 3 2) (side 3 1) :=
  ⟨(globular 3 1).coordinates,(globular 3 2).coordinates,second_side⟩

def third : FaceData test faces₃ (cells 3 2) (cells 3 3) (side 3 2) :=
  ⟨(globular 3 2).coordinates,(globular 3 3).coordinates,third_side⟩

theorem paths {l : Three.Hom A B} {t : E → (cells 3 1).obj B}
    {a : E → Bool → (cells 3 0).obj A} :
    Generated (n := 3) 0 l t a ↔
    test.Adjoins faces₁ l (fun i => (globular 3 1).name (t i))
      (fun i e => (globular 3 0).name (a i e)) := first.internal_iff

theorem plane {m : Three.Hom A B} {s : I → (cells 3 2).obj B}
    {b : I → Bool → (cells 3 1).obj A} :
    Generated (n := 3) 1 m s b ↔
    test.Adjoins faces₂ m (fun i => (globular 3 2).name (s i))
      (fun i e => (globular 3 1).name (b i e)) := second.internal_iff

theorem space {k : Three.Hom A B} {u : J → (cells 3 3).obj B}
    {c : J → Bool → (cells 3 2).obj A} :
    Generated (n := 3) 2 k u c ↔
    test.Adjoins faces₃ k (fun i => (globular 3 3).name (u i))
      (fun i e => (globular 3 2).name (c i e)) := third.internal_iff

/-- Freeness on a set of objects, tested against all strict three-categories. -/
def Discrete (v : O → (cells 3 0).obj A) :=
  ∀ {B : Three.Obj} (b : O → (cells 3 0).obj B), ∃ p : Three.Hom A B,
    (∀ i, (cells 3 0).map p (v i) = b i) ∧
    ∀ q : Three.Hom A B, (∀ i, (cells 3 0).map q (v i) = b i) → q = p

def vertices (D : Points O) (i : O) : (cells 3 0).obj D.obj := first.lower.read (D.vertex i)

theorem discrete (D : Points O) : Discrete (vertices D) := by
  intro B b
  obtain ⟨p,e,m⟩ := D.free (fun i => first.lower.name (b i))
  exact ⟨p,fun i => ((first.lower.post_eq _ _ _).mp (e i)).trans (first.lower.right _),
    fun q k => m q fun i => (first.lower.post_eq _ _ _).mpr ((k i).trans (first.lower.right _).symm)⟩

end
end WeakUnits.StrictTower.Globes
