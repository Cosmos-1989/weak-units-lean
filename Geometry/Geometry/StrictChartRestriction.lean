module
public import Geometry.StrictComputadSubdivisionTheorem

@[expose] public section

/-! # Restricting an isomorphism of subdivisions to the actual base objects -/
namespace WeakUnits.Geometry.Subdivision.StrictComputad
open CategoryTheory
open Theta Theta.Site Theta.Collapse StrictTower
open StrictTower.Globes.Internal (Computad)
open Universal
noncomputable section
variable (P : Globes.Internal.Computad) (r : P.Arrow)

/-- Transport only the equality of the two principal labels. -/
def relabel {z w : P.partitions.Top} (h : z = w) :
    IsoCat (Four.All P.partitions z) (Four.All P.partitions w) := by
  subst w
  exact IsoCat.refl _

theorem relabel_shape {z w : P.partitions.Top} (h : z = w) (p : Four.All P.partitions z) :
    ((relabel P h).functor.obj p).data.shape = p.data.shape := by
  subst w
  rfl

def over {A : Type} [SmallCategory A] {z : P.partitions.Top}
    (h : P.enter r = z) (i : IsoCat A (Four.All P.partitions z)) : IsoCat (All P r) A :=
  ((inFour P r).trans (relabel P ((P.raised r).trans h))).trans i.symm

theorem over_shape {A : Type} [SmallCategory A] {z : P.partitions.Top}
    (h : P.enter r = z) (i : IsoCat A (Four.All P.partitions z)) (p : All P r) :
    (i.functor.obj ((over P r h i).functor.obj p)).data.shape = (Ambient.inc 3).obj p.shape :=
  let q := (inFour P r).functor.obj p
  let u := (P.raised r).trans h
  (congrArg (fun t : Four.All P.partitions z => t.data.shape)
    (CategoryTheory.Functor.congr_obj i.counit_eq ((relabel P u).functor.obj q))).trans
    (relabel_shape P u q)

section
variable {A B : Type} [SmallCategory A] [SmallCategory B]
    (e : IsoCat A B) (U : ObjectProperty A) (W : ObjectProperty B)

abbrev selectFunctor (h : ∀ a, U a ↔ W (e.functor.obj a)) :
    U.FullSubcategory ⥤ W.FullSubcategory :=
  W.lift (U.ι ⋙ e.functor) (fun a => (h a.obj).mp a.property)

def selected (h : ∀ a, U a ↔ W (e.functor.obj a)) :
    IsoCat U.FullSubcategory W.FullSubcategory := by
  let F := selectFunctor e U W h
  letI : F.IsIso := {
    bijective_obj := by
      constructor
      · rintro ⟨x,u⟩ ⟨y,v⟩ t
        have l : e.functor.obj x = e.functor.obj y := congrArg (fun a => a.obj) t
        obtain rfl := e.functor.bijective_obj.1 l
        rfl
      · rintro ⟨y,k⟩
        obtain ⟨x,rfl⟩ := e.functor.bijective_obj.2 y
        exact ⟨⟨x,(h x).mpr k⟩,rfl⟩ }
  exact F.asIsomorphism

theorem selected_inclusion (h : ∀ a, U a ↔ W (e.functor.obj a)) :
    (selected e U W h).functor ⋙ W.ι = U.ι ⋙ e.functor := rfl

end

end
end WeakUnits.Geometry.Subdivision.StrictComputad
