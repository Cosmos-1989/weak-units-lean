module
public import Geometry.RecursiveHomCriterion

@[expose] public section

/-! # Essential surjectivity on the ordinary category of equivalence classes -/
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
namespace OrdinaryShadow
open Spine Ends
variable {X Y : Models (n+1)} (f : X ⟶ Y)

theorem valid (X : Models (n+1)) : T (expand X.obj) :=
  (tuples_iff _).mp X.property

abbrev shadow (X : Models (n+1)) := Categories.Object (ordinaryTruncation (valid X))
def action (f : X ⟶ Y) : shadow X ⥤ shadow Y :=
  Categories.functor (ordinaryMap (valid X) (valid Y) (expandMap f.hom))

theorem surjective_iff {C D : Ordinary.Category.{0,0}} (F : Ordinary.Fun C D) :
    (Categories.functor F).EssSurj ↔ Ordinary.EssentiallySurjective F := by
  constructor
  · intro e y
    obtain ⟨x,⟨u⟩⟩ := e.mem_essImage ⟨y⟩
    exact ⟨x.val,⟨⟨u.inv,u.hom,u.inv_hom_id,u.hom_inv_id⟩⟩⟩
  intro e
  constructor
  intro y
  obtain ⟨x,⟨u⟩⟩ := e y.val
  exact ⟨⟨x⟩,⟨(Categories.iso u).symm⟩⟩

theorem equivalences :
    maps (n+1) f.hom ↔ (action f).EssSurj ∧ Local (inner X.property) (inner Y.property) f.hom := (Ends.criterion f.hom X.property Y.property).trans
    (and_congr (surjective_iff (ordinaryMap (valid X) (valid Y) (expandMap f.hom))).symm Iff.rfl)

theorem equivalence_on_classes (w : maps (n+1) f.hom) :
    (action f).IsEquivalence :=
  Categories.equivalence (trunc_equivalence (reflected n) (valid X) (valid Y)
    (f := expandMap f.hom) w)

end OrdinaryShadow
end
end WeakUnits.Geometry.Multi.Iteration
