module
public import Geometry.ShiftedHorns

@[expose] public section

/-! # Base change of right fibrations in pointwise coordinates -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

def changeBase (f : X ⟶ Y) (g : Z ⟶ Y) : SSet.{u} where
  obj a := { x : X.obj a × Z.obj a // f.app a x.1 = g.app a x.2 }
  map u := ↾fun x => ⟨(X.map u x.val.1,Z.map u x.val.2),
    (ConcreteCategory.congr_hom (f.naturality u) x.val.1).trans
      ((congrArg (Y.map u) x.property).trans
        (ConcreteCategory.congr_hom (g.naturality u) x.val.2).symm)⟩
  map_id a := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom (X.map_id a) _)
      (ConcreteCategory.congr_hom (Z.map_id a) _))
  map_comp u v := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom (X.map_comp u v) _)
      (ConcreteCategory.congr_hom (Z.map_comp u v) _))

def left (f : X ⟶ Y) (g : Z ⟶ Y) : changeBase f g ⟶ X where
  app _ := ↾fun x => x.val.1
  naturality _ _ _ := rfl

def right (f : X ⟶ Y) (g : Z ⟶ Y) : changeBase f g ⟶ Z where
  app _ := ↾fun x => x.val.2
  naturality _ _ _ := rfl

def along (p : X ⟶ Y) (a : Faces X i) : Faces Y i :=
  fun j hj => p.app _ (a j hj)

theorem Compatible.along {a : Faces X i} (h : Compatible a) (p : X ⟶ Y) :
    Compatible (Joyal.along p a) := by
  cases n with
  | zero => exact trivial
  | succ n =>
    apply compatible.mpr
    intro j k hj hk e
    unfold Joyal.along
    rw [← SSet.δ_naturality_apply,← SSet.δ_naturality_apply,compatible.mp h j k hj hk e]

theorem RightFib.change {g : Z ⟶ Y} (h : RightFib g) (f : X ⟶ Y) :
    RightFib (left f g) := by
  intro n i hi a e x t
  obtain ⟨z,u,v⟩ := h hi (along (right f g) a) (e.along _) (f.app _ x) (by
    intro j hj
    exact (a j hj).property.symm.trans
      ((congrArg (f.app _) (t j hj)).trans (SSet.δ_naturality_apply f j x)))
  exact ⟨⟨(x,z),u.symm⟩,rfl,fun j hj => Subtype.ext (Prod.ext (t j hj).symm (v j hj))⟩

end
end WeakUnits.Geometry.Joyal
