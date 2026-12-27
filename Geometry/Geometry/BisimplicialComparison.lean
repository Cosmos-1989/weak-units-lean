module
public import Geometry.StringNerve

@[expose] public section

/-! # Natural identification of both directions of the Rezk diagram -/

namespace WeakUnits.Geometry.Strings
open CategoryTheory Opposite Categories
open scoped Simplicial
noncomputable section
universe u v
variable {C D : Ordinary.Relative.{u,v}} {m n k l : ℕ}

open CutMaps.Nerve (ordinal)
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

/-- Rows in the grid model, including all horizontal operators. -/
def grids (C : Ordinary.Relative.{u,v}) : SimplexCategoryᵒᵖ ⥤ SSet.{max u v} where
  obj a := level C a.unop.len
  map d := horizontal C d.unop
  map_id _ := rfl
  map_comp _ _ := rfl

/-- In horizontal degree k take the ordinary nerve of the wide
subcategory of [k]-diagrams with objectwise weak arrows. -/
def classifying (C : Ordinary.Relative.{u,v}) [(weak C).IsMultiplicative] :
    SimplexCategoryᵒᵖ ⥤ SSet.{max u v} where
  obj a := CategoryTheory.nerve (Diagrams C a.unop.len)
  map d := CategoryTheory.nerveMap (restrict C d.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

def identification (C : Ordinary.Relative.{u,v}) [(weak C).IsMultiplicative] :
    grids C ≅ classifying C :=
  NatIso.ofComponents (fun a => toNerve C a.unop.len) (fun d => horizontal_square d.unop)

def pushGrid (F : Ordinary.RelFun C D) : grids C ⟶ grids D where
  app i := rowMap F i.unop.len
  naturality _ _ _ := rfl

def push (F : Ordinary.RelFun C D) : classifying C ⟶ classifying D where
  app i := CategoryTheory.nerveMap (send F i.unop.len)
  naturality _ _ _ := by
    apply SSet.hom_ext
    intro a
    apply ConcreteCategory.hom_ext
    intro x
    exact CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

theorem comparison (F : Ordinary.RelFun C D) :
    pushGrid F ≫ (identification D).hom = (identification C).hom ≫ push F :=
  NatTrans.ext (funext fun a => natural F a.unop.len)

theorem on_component (F : Ordinary.RelFun C D) (k : ℕ) :
    (push F).app (op ⦋k⦌) = CategoryTheory.nerveMap (send F k) := rfl

end
end WeakUnits.Geometry.Strings
