module
public import Geometry.NonunitalCoproducts
public import Geometry.PositiveIndices
public import WeakUnits.PositiveNerveSums
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

@[expose] public section

/-! # Strict preservation of coproducts by the positive nerve -/
namespace WeakUnits.Geometry.Disjoint
open CategoryTheory Limits Categories Cells.Native
open Cells.Native.Union.Raw
open Sites Theta Theta.Site Theta.Positive
open scoped Simplicial
noncomputable section
variable {n : ℕ} {I : Type}
variable (X : I → Raw n)
def positiveNerve (n : ℕ) : Raw n ⥤ PositiveDiagram (site n) where
  obj a := positive (Union.Raw.nerve a.val)
  map f := positiveMap ((show Union.Raw.Map _ _ from f).onNerve.mor PUnit.unit)
  map_id a := by
    apply NatTrans.ext
    funext t
    apply SSet.hom_ext
    intro k
    exact ConcreteCategory.hom_ext _ _ fun x => Tower.Strict.app_id a.val t.unop PUnit.unit x
  map_comp f g := by
    apply NatTrans.ext
    funext t
    apply SSet.hom_ext
    intro k
    exact ConcreteCategory.hom_ext _ _ fun x => Tower.Strict.app_seq f g t.unop PUnit.unit x

abbrev family (X : I → Raw n) (i : I) := (X i).val

def separate : (positiveNerve n).obj (rawObj X) ≅ positive (tagged (family X)) where
  hom := positiveMap (Union.Raw.split (family X))
  inv := positiveMap (assemble (family X))
  hom_inv_id := by
    apply NatTrans.ext
    funext t
    apply SSet.hom_ext
    intro k
    exact ConcreteCategory.hom_ext _ _ fun x => (onto (family X) t.unop x).choose_spec
  inv_hom_id := by
    apply NatTrans.ext
    funext t
    apply SSet.hom_ext
    intro k
    exact ConcreteCategory.hom_ext _ _ fun x =>
      inj (family X) t.unop (onto (family X) t.unop (combine _ _ x)).choose_spec

variable {D : PositiveDiagram (site n)}
def combineMaps (u : ∀ i, (positiveNerve n).obj (X i) ⟶ D) :
    positive (tagged (family X)) ⟶ D where
  app a :=
    { app b := ↾fun x => ((u x.1).app a).app b x.2
      naturality := by
        intro b c g
        exact ConcreteCategory.hom_ext _ _ fun x =>
          ConcreteCategory.congr_hom (((u x.1).app a).naturality g) x.2 }
  naturality := by
    intro a b g
    apply SSet.hom_ext
    intro k
    exact ConcreteCategory.hom_ext _ _ fun x => ConcreteCategory.congr_hom
      (NatTrans.congr_app ((u x.1).naturality g) k) x.2

theorem commute (i : I) :
    (positiveNerve n).map (rawInc X i) ≫ (separate X).hom =
      positiveMap (Assembly.inj (fun i => Union.Raw.nerve (family X i)) i) := by
  apply NatTrans.ext
  funext t
  apply SSet.hom_ext
  intro k
  exact ConcreteCategory.hom_ext _ _ fun x =>
    inj (family X) t.unop (onto (family X) t.unop (combine _ _ ⟨i,x⟩)).choose_spec

def imageColimit : IsColimit ((positiveNerve n).mapCocone (rawCofan X)) where
  desc s := (separate X).hom ≫ combineMaps X (fun i => s.ι.app ⟨i⟩)
  fac s j := by
    change (positiveNerve n).map (rawInc X j.as) ≫ _ ≫ _ = _
    rw [← Category.assoc, commute]
    rfl
  uniq s m h := by
    apply (cancel_epi (separate X).inv).mp
    erw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    apply NatTrans.ext
    funext a
    apply SSet.hom_ext
    intro b
    exact ConcreteCategory.hom_ext _ _ fun x => ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app (h ⟨x.1⟩) a) b) x.2

theorem preserves : PreservesColimit (Discrete.functor X) (positiveNerve n) :=
  preservesColimit_of_preserves_colimit_cocone (rawColimit X) (imageColimit X)

end
end WeakUnits.Geometry.Disjoint
