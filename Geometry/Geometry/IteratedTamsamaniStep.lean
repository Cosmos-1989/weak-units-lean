module
public import Geometry.IteratedTamsamaniData

@[expose] public section

/-! # Recursive weak arrows test essential surjectivity and hom arrows in the preceding stage -/
namespace WeakUnits.Geometry.Multi.Iteration.Iterated
open CategoryTheory Opposite CategoryTheory.Limits
open scoped Simplicial CategoryTheory.Prod
noncomputable section
variable {n : ℕ}
namespace Level
variable (L : Level n) {X Y : L.Stage}
def encode : L.Stage ⥤ Models (n+1) :=
  L.flattenStage ⋙ RecursiveModel.encode n

instance : L.encode.IsIso := by unfold encode; infer_instance

abbrev ordinary (X : L.Stage) := OrdinaryShadow.shadow (L.encode.obj X)

def truncation (f : X ⟶ Y) : L.ordinary X ⥤ L.ordinary Y :=
  OrdinaryShadow.action (L.encode.map f)

def hom (X : L.Stage) (x y : L.ordinary X) : L.Obj :=
  L.view.strictInv.obj (OrdinaryShadow.hom (L.encode.obj X) x y)

def homMap (f : X ⟶ Y) (x y : L.ordinary X) :
    L.hom X x y ⟶ L.hom Y ((L.truncation f).obj x) ((L.truncation f).obj y) :=
  L.view.strictInv.map (OrdinaryShadow.onHom (L.encode.map f) x y)

def equivalent : MorphismProperty L.Stage := fun X _ f =>
  (L.truncation f).EssSurj ∧ ∀ x y : L.ordinary X, L.weak (L.homMap f x y)

theorem detection : Detects L.encode L.equivalent (rowWeak (n+1)) := by
  intro X Y f
  exact (OrdinaryShadow.criterion (L.encode.map f)).trans
    (and_congr Iff.rfl (forall_congr' fun x => forall_congr' fun y =>
      (Detects.back L.marks (OrdinaryShadow.onHom (L.encode.map f) x y)).symm))

def successor : Level (n+1) where
  Obj := L.Stage
  weak := L.equivalent
  discrete X := DiscreteObject L.discrete X.obj
  view := L.encode
  marks := L.detection
  points X := discrete_iff (L.view ⋙ (admissible n).ι) L.discrete L.points X.obj

end Level

/-- At each successor the simplicial object takes values in the previous category. -/
def stages (n : ℕ) : Level n :=
  Nat.rec (motive := Level) initial (fun _ L => L.successor) n

end
end WeakUnits.Geometry.Multi.Iteration.Iterated
