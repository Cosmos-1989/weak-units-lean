module
public import Geometry.OrdinaryCategories
public import Geometry.RealizedDiagrams
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

@[expose] public section

/-! # The nerve of an arbitrary small category in string and functor coordinates -/

namespace WeakUnits.Geometry.Categories
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
variable {I J : Ordinary.Category.{0,0}} {n : ℕ}

def chain (p : Bar.String I n) : ComposableArrows (Object I) n where
  obj i := ⟨p.obj i.val (Nat.le_of_lt_succ i.isLt)⟩
  map {_ j} f := p.hom _ _ (leOfHom f) (Nat.le_of_lt_succ j.isLt)
  map_id _ := p.unit _ _
  map_comp _ _ := (p.comp _ _ _ _ _ _).symm

def string (p : ComposableArrows (Object I) n) : Bar.String I n where
  obj i h := (p.obj ⟨i,Nat.lt_succ_of_le h⟩).val
  hom i j a h := p.map (homOfLE
    (show (⟨i,Nat.lt_succ_of_le (a.trans h)⟩ : Fin (n+1)) ≤ ⟨j,Nat.lt_succ_of_le h⟩ from a))
  unit i h := p.map_id ⟨i,Nat.lt_succ_of_le h⟩
  comp i j k a b h := (p.map_comp
    (homOfLE (show (⟨i,Nat.lt_succ_of_le (a.trans (b.trans h))⟩ : Fin (n+1)) ≤
      ⟨j,Nat.lt_succ_of_le (b.trans h)⟩ from a))
    (homOfLE (show (⟨j,Nat.lt_succ_of_le (b.trans h)⟩ : Fin (n+1)) ≤
      ⟨k,Nat.lt_succ_of_le h⟩ from b))).symm

def chains (I : Ordinary.Category.{0,0}) (n : ℕ) :
    Bar.String I n ≃ ComposableArrows (Object I) n where
  toFun := chain
  invFun := string
  left_inv _ := rfl
  right_inv _ := CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

def barNerve (I : Ordinary.Category.{0,0}) :
    diagram (Bar.nerve I) ≅ CategoryTheory.nerve (Object I) :=
  NatIso.ofComponents (fun x => (chains I x.unop.len).toIso) (by
    intro x y f
    apply ConcreteCategory.hom_ext
    intro p
    exact CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl))

theorem bar_natural (F : Ordinary.Fun I J) :
    arrow (Bar.induced F) ≫ (barNerve J).hom =
      (barNerve I).hom ≫ CategoryTheory.nerveMap (functor F) := by
  apply SSet.hom_ext
  intro x
  apply ConcreteCategory.hom_ext
  intro p
  exact CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

def barSpace (I : Ordinary.Category.{0,0}) :
    space (Bar.nerve I) ≃ₜ SSet.toTop.obj (CategoryTheory.nerve (Object I)) :=
  TopCat.homeoOfIso (SSet.toTop.mapIso (barNerve I))

end
end WeakUnits.Geometry.Categories
