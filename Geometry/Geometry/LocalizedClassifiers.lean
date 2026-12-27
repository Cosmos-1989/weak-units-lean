module
public import Geometry.LocalDiagrams
public import Geometry.EqualityOnCompleteTests

@[expose] public section

/-! # The prescribed postcomposition functors are inverse on every complete test -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Rezk.Kan.MG (Chain)
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {H Z : Diagram.{1}} {m n k : ℕ}

open Rezk.Kan hiding pre post
variable {K L : SSet.{1}}

open Strings (identification classifying push comparison)
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

variable {F : RelFun C D} {G : RelFun D C}

def pullback (F : RelFun C D) (H : Diagram.{1}) : Inverting D H ⟶ Inverting C H :=
  Large.induced (MG.pull F (read H))

omit [(weak C).IsMultiplicative] [(weak D).IsMultiplicative] in
theorem pullback_map (F : RelFun C D) (H : Diagram.{1}) :
    pullback F H ≫ forgetMarks C H = forgetMarks D H ≫ pre (ordinaryMap F) H := rfl

theorem pullback_natural (F : RelFun C D) (H : Diagram.{1}) :
    test D H ≫ pullback F H = pre (transport F) H ≫ test C H := by
  apply (cancel_mono (forgetMarks C H)).mp
  rw [Category.assoc,Category.assoc,pullback_map,test_map,← Category.assoc,test_map,
    ← pre_comp,← pre_comp,natural]

omit [(weak C).IsMultiplicative] [(weak D).IsMultiplicative] in
theorem inverting_inverse (d : MG.Paired F G) (e : Complete H) :
    Large.Path (𝟙 (Inverting C H)) (pullback G H ≫ pullback F H) :=
  Large.path (d e).2

theorem strings_inverse (d : MG.Paired F G) (e : Complete H) :
    Large.Path (𝟙 (Mapping (classifying C) H)) (pre (push G) H ≫ pre (push F) H) :=
  on_inverse (inverse_on_strings d) e

theorem complete_inverse (d : MG.Paired F G) (H : Diagram.{1}) :
    Large.Path (𝟙 (Mapping (localized C) H)) (pre (transport G) H ≫ pre (transport F) H) := by
  have h := d.inverses (MG.presents (identities C)) (MG.presents (identities D))
    (f := CSS.induced F) (g := CSS.induced G) (.refl _) (.refl _)
  exact Large.path (((h.1.pre (retract _)).post (unit _)).before (read H)).zero

theorem equalized (d : MG.Paired F G) :
    AreEqualizedByLocalization tested (push F ≫ push G) (𝟙 _) := by
  let _ := mathlib_localization
  exact (areEqualizedByLocalization_iff realizeHo tested _ _).mpr
    (by rw [realizeHo.map_comp,realizeHo.map_id,inverse_on_strings d])

/-- The same maps remain inverse under every functor which inverts
the equivalences detected by all complete Segal mapping spaces. -/
def anyTarget (d : MG.Paired F G) {T : Type*} [Category* T]
    (L : Diagram.{1} ⥤ T) (k : tested.IsInvertedBy L) :
    L.obj (classifying C) ≅ L.obj (classifying D) where
  hom := L.map (push F)
  inv := L.map (push G)
  hom_inv_id := by rw [← L.map_comp,(equalized d).map_eq_of_isInvertedBy L k,L.map_id]
  inv_hom_id := by rw [← L.map_comp,(equalized d.swap).map_eq_of_isInvertedBy L k,L.map_id]

end
end WeakUnits.Geometry.Localization
