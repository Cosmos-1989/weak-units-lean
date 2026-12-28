module
public import Geometry.SkeletonTransport

@[expose] public section

/-! # Taking Mathlib path components on all shapes and all transformations -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {S : Support C} {d : Height S} {H : Reduction C D} {X Y : Pre C} {n : ℕ}

open SSet
variable {F G K : Full C}

def classes (F : Full C) : SetPre C where
  obj x := π₀ (F.obj (op x))
  res f := mapπ₀ (F.map (opHom f))
  ident := by
    intro x t
    exact (congrArg (fun z => mapπ₀ z t) (F.map_id (op x))).trans (mapπ₀_id_apply _)
  comp := by
    intro x y z f g t
    exact (mapπ₀_comp_apply (F.map (opHom g)) (F.map (opHom f)) t).symm.trans
      (congrArg (fun h => mapπ₀ h t) (F.map_comp (opHom g) (opHom f)).symm)

def classesMap (f : F ⟶ G) : NatMap (classes F) (classes G) where
  app {x} := mapπ₀ (f.app (op x))
  natural := by
    intro x y a t
    exact (mapπ₀_comp_apply _ _ t).symm.trans
      ((congrArg (fun h => mapπ₀ h t) (f.naturality (opHom a))).trans
        (mapπ₀_comp_apply _ _ t))

theorem classes_comp (f : F ⟶ G) (g : G ⟶ K) :
    (classesMap f).seq (classesMap g) = classesMap (f ≫ g) :=
  NatMap.ext fun {_} t => (mapπ₀_comp_apply _ _ t).symm

theorem classes_cancel {f : F ⟶ G} {g : G ⟶ F} (h : f ≫ g = 𝟙 _) {x : C.Obj}
    (t : (classes F).obj x) : (classesMap g).app ((classesMap f).app t) = t :=
  (mapπ₀_comp_apply _ _ t).symm.trans
    ((congrArg (fun v => mapπ₀ v t) (NatTrans.congr_app h (op x))).trans (mapπ₀_id_apply _))

def classesIso (e : F ≅ G) : SetIso (classes F) (classes G) :=
  ⟨classesMap e.hom,classesMap e.inv,classes_cancel e.hom_inv_id,classes_cancel e.inv_hom_id⟩

def toClasses (F : Full C) : SetIso (read F).pi (classes F) where
  «to» := {
    app := fun {x} => Small.components (F.obj (op x))
    natural := fun _ t => Quotient.inductionOn t (fun _ => rfl)
  }
  inv := {
    app := fun {x} => (Small.components (F.obj (op x))).symm
    natural := fun _ t => π₀.rec (fun _ => rfl) t
  }
  left := fun _ => (Small.components _).symm_apply_apply _
  right := fun _ => (Small.components _).apply_symm_apply _

theorem classes_natural (f : F ⟶ G) :
    (readMap f).pi.seq (toClasses G).to = (toClasses F).to.seq (classesMap f) :=
  NatMap.ext fun {_} t => Quotient.inductionOn t fun _ => rfl

end
end WeakUnits.Geometry.Sites.Skeleton
