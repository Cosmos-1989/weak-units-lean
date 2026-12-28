module
public import Geometry.FixedBoundary
public import Geometry.PositiveRan
public import Geometry.FullDiagrams
public import WeakUnits.RightKan
public import WeakUnits.FixedNatural

@[expose] public section

/-! # The lower skeleton as a right Kan extension on the simplicial presheaf category -/

namespace WeakUnits.Geometry.Sites.Skeleton
open CategoryTheory Opposite Limits
open scoped Simplicial
open Theta Theta.Site
noncomputable section
variable {C D : Theta.Cat} {S : Support C} {d : Height S} {H : Reduction C D} {X Y : Pre C} {n : ℕ}

def functor (i : Theta.Fun D C) : Sites.Shape D ⥤ Sites.Shape C where
  obj := i.obj
  map := i.map
  map_id := i.ident
  map_comp := i.comp

abbrev res (i : Theta.Fun D C) := (functor i).op

def fromDiagram (G : Full C) (X : Pre C) :
    Transform (read G) X ≃ (G ⟶ simplicial X) where
  toFun a := (recover G).inv ≫ transform a
  invFun v := {
    val := fun x => extract (v.app (op x))
    natural := by
      intro x y m g t
      exact congrArg (fun a : G.obj (op y) ⟶ diagram (X.obj x) =>
        (extract a).app (m := m) t) (v.naturality (opHom g))
  }
  left_inv _ := Transform.ext fun _ _ _ => rfl
  right_inv _ := NatTrans.ext (funext fun _ =>
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

variable (b : Basis d H) (X : Pre C)

def evaluation (b : Basis d H) (X : Pre C) :
    res H.i ⋙ simplicial (d.right X) ⟶ simplicial (X.pull H.i) :=
  transform (b.evaluate (Transform.id (d.right X)))

def restriction (b : Basis d H) (G : Full C) :
    Transform (read G) (d.right X) ≃ Transform (read (res H.i ⋙ G)) (X.pull H.i) where
  toFun := b.evaluate
  invFun := b.rightExtend (Y := read G) (X := X)
  left_inv := b.extend_evaluate
  right_inv := b.evaluate_extend (Y := read G) (X := X)

def transpose (b : Basis d H) (G : Full C) :
    (G ⟶ simplicial (d.right X)) ≃ (res H.i ⋙ G ⟶ simplicial (X.pull H.i)) :=
  (fromDiagram _ _).symm.trans ((restriction X b G).trans (fromDiagram _ _))

theorem transpose_eq {G : Full C} (v : G ⟶ simplicial (d.right X)) :
    transpose X b G v = (res H.i).whiskerLeft v ≫ evaluation b X :=
  NatTrans.ext (funext fun _ => SSet.hom_ext fun _ =>
    ConcreteCategory.hom_ext _ _ fun _ => rfl)

def lift (A : (res H.i).RightExtension (simplicial (X.pull H.i))) :
    A ⟶ Functor.RightExtension.mk (simplicial (d.right X)) (evaluation b X) :=
  CostructuredArrow.homMk ((transpose X b A.left).symm A.hom)
    ((transpose_eq b X _).symm.trans ((transpose X b A.left).apply_symm_apply A.hom))

theorem unique (A : (res H.i).RightExtension (simplicial (X.pull H.i)))
    (f : A ⟶ Functor.RightExtension.mk (simplicial (d.right X)) (evaluation b X)) :
    f = lift b X A := by
  apply CostructuredArrow.hom_ext
  apply (transpose X b A.left).injective
  rw [transpose_eq,transpose_eq]
  exact (CostructuredArrow.w f).trans (CostructuredArrow.w (lift b X A)).symm

theorem isRightKanExtension :
    (simplicial (d.right X)).IsRightKanExtension (evaluation b X) :=
  ⟨⟨Limits.IsTerminal.ofUniqueHom (lift b X) (unique b X)⟩⟩

def pointwiseExtension :
    (Functor.RightExtension.mk (simplicial (d.right X)) (evaluation b X)).IsPointwiseRightKanExtension :=
  letI := isRightKanExtension b X
  Functor.isPointwiseRightKanExtensionOfIsRightKanExtension _ _

end
end WeakUnits.Geometry.Sites.Skeleton
