module
public import Geometry.FunctorialCylinders

@[expose] public section

/-! # A strict functor on all marked positive diagrams and its natural unit -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite Limits
open scoped Simplicial
noncomputable section
open Theta Theta.Site


open Theta.Positive
namespace MarkedCompletion
open Cylinders
open Disks (globes)
variable {n : ℕ} {P Q R : Positive.Space (site n)}
    (A : Marking (globes n) P) {D : Marking (globes n) Q} {E : Marking (globes n) R}

structure PositiveDiagram (n : ℕ) where
  space : Positive.Space (site n)
  marking : Marking (globes n) space

instance (n : ℕ) : Category.{0} (PositiveDiagram n) where
  Hom U V := Marking.Hom U.marking V.marking
  id U := Marking.Hom.unit U.marking
  comp h k := Marking.Hom.seq h k
  id_comp _ := Marking.Hom.ext rfl
  comp_id _ := Marking.Hom.ext rfl
  assoc _ _ _ := Marking.Hom.ext rfl

def realization (n : ℕ) : PositiveDiagram n ⥤ Full (theta n) where
  obj U := completed U.marking
  map h := send h
  map_id _ := send_id _
  map_comp h k := send_comp h k

def prescribedFunctor (n : ℕ) : PositiveDiagram n ⥤ Full (theta n) where
  obj U := prescribed U.marking
  map h := transform (Realization.send h)
  map_id U := read_injective (Realization.send_unit U.marking)
  map_comp h k := read_injective (Realization.send_comp h k)

def comparison (n : ℕ) : realization n ≅ prescribedFunctor n :=
  NatIso.ofComponents (fun U => iso U.marking) (fun h => natural h)

def kan (n : ℕ) : PositiveDiagram n ⥤ Full (theta n) where
  obj U := simplicial ((Forms.thetaForms n).lan U.space)
  map h := leftKan h
  map_id U := by
    apply read_injective
    apply Transform.ext
    rintro x m ⟨y,f,w,s⟩
    exact (Forms.thetaForms n).on_sum (Marking.Hom.unit U.marking).map w s
  map_comp h k := read_injective ((Forms.thetaForms n).map_comp h.map k.map)

def insert (n : ℕ) : kan n ⟶ realization n where
  app U := unit U.marking
  naturality _ _ h := (natural_unit h).symm

theorem insert_mono (n : ℕ) : CategoryTheory.Mono (insert n) :=
  (NatTrans.mono_iff_mono_app _).mpr fun U => mono U.marking

end MarkedCompletion
end
end WeakUnits.Geometry.Sites
