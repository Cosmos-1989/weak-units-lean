module
public import Geometry.FullSubcomplex

@[expose] public section

/-! # The full subcomplex of the arrow quasicategory on the isomorphisms -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open MonoidalCategory MonoidalClosed
variable {P : X _⦋0⦌ → Prop}

open Joyal.Prism (atPoint endAt Good)
open SSet.HomotopyCategory (homMk)
namespace Inv

abbrev arrows (X : SSet.{u}) := (ihom (Δ[1] : SSet.{u})).obj X
abbrev ev (X : SSet.{u}) : Δ[1] ⊗ arrows X ⟶ X := (ihom.ev _).app X
def invertible (X : SSet.{u}) (x : (arrows X) _⦋0⦌) := IsoEdge (X := X) (atPoint (ev X) x)
abbrev obj (X : SSet.{u}) : SSet.{u} := full (invertible X)
abbrev into (X : SSet.{u}) : obj X ⟶ arrows X := (full (invertible X)).ι

theorem quasi [X.Quasicategory] : (obj X).Quasicategory :=
  full_quasi (invertible X)

theorem at_natural (f : Δ[1] ⊗ Y ⟶ X) (i : Z ⟶ Y) (z : Z _⦋0⦌) :
    atPoint (Δ[1] ◁ i ≫ f) z = atPoint f (i.app _ z) :=
  congrArg (f.app _) (Prod.ext rfl (SSet.σ_naturality_apply i 0 z))

theorem curry_good (f : Δ[1] ⊗ Y ⟶ X) (h : Good f) :
    ∀ y, invertible X ((curry f).app _ y) := by
  intro y
  unfold invertible
  rw [← at_natural, ← uncurry_eq, uncurry_curry]
  exact h y

def name (f : Δ[1] ⊗ Y ⟶ X) (h : Good f) : Y ⟶ obj X :=
  fullLift (curry f) (curry_good f h)

def path (f : Y ⟶ obj X) : Δ[1] ⊗ Y ⟶ X := uncurry (f ≫ into X)

theorem good (f : Y ⟶ obj X) : Good (path f) := by
  intro y
  unfold path
  rw [uncurry_eq, at_natural]
  exact full_at (f.app _ y)

theorem path_name (f : Δ[1] ⊗ Y ⟶ X) (h : Good f) :
    path (name f h) = f := uncurry_curry f

theorem path_injective {f g : Y ⟶ obj X} (h : path f = path g) : f = g :=
  (cancel_mono (into X)).mp (uncurry_injective h)

theorem path_pre (f : Y ⟶ obj X) (i : Z ⟶ Y) :
    path (i ≫ f) = Δ[1] ◁ i ≫ path f := by rw [path,Category.assoc,uncurry_natural_left,path]

def atEnd (X : SSet.{u}) (i : Fin 2) : obj X ⟶ X :=
  endAt _ i ≫ path (𝟙 _)

theorem atEnd_fac (f : Y ⟶ obj X) (i : Fin 2) :
    f ≫ atEnd X i = endAt Y i ≫ path f := by
  rw [atEnd,← Category.assoc,← Prism.end_map,Category.assoc,← path_pre,Category.comp_id]

end Inv
end
end WeakUnits.Geometry.Joyal
