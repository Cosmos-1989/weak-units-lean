module
public import Geometry.ChoiceHomotopy
public import Geometry.TupleComposition

@[expose] public section

/-! # The mapping-space square for strictly commuting localization data -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {m n k : ℕ}
open Rezk.Kan hiding pre post
variable {X Y Z : SSet.{1}}
variable {F : RelFun C D} {G : RelFun D C}
open SegalFibre (Detected)
open Tamsamani
open scoped WeakUnits.Geometry.Strings WeakUnits.Geometry.Sites WeakUnits.Geometry.Multi

open SimplicialHo (Related Pair Categorical)
open Joyal.Marked (IsLocalization)
variable {i : original C ⟶ X} {j : original D ⟶ Y} {p : X ⟶ Y} {q : Y ⟶ X}
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]

open SSet (π₀ mapπ₀ mapHomotopyCategory)
open SSet.HomotopyCategory (mk homMk)
open Rectangular (edgeAt edgeClasses onPair)

open Rectangular (pairVertices images sendMaps images_comp sendMaps_comp)
variable {r : quasi C ⟶ X} {s : quasi D ⟶ Y}

theorem sends_canonical (F : RelFun C D) (x y : C.Obj) :
    images (inducedQuasi F) (pairAt (quasiUnit C) x y) =
      pairAt (quasiUnit D) (F.obj x) (F.obj y) :=
  induced_endpoints F x y

omit [(weak C).IsMultiplicative] [(weak D).IsMultiplicative] in
theorem sends_original (F : RelFun C D) (e : i ≫ p = originalMap F ≫ j) (x y : C.Obj) :
    images p (pairAt i x y) = pairAt j (F.obj x) (F.obj y) := by
  have h (z : C.Obj) : p.app _ (imageVertex i z) = imageVertex j (F.obj z) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌))
      (CategoryTheory.nerveEquiv.symm (⟨z⟩ : Base C))).trans (congrArg (j.app (op ⦋0⦌))
        (CategoryTheory.nerveMap_app_mk₀ (localizer F).functor ⟨z⟩))
  exact (Rectangular.pair_images p (imageVertex i x) (imageVertex i y)).trans
    (congrArg₂ (@pairVertices Y) (h x) (h y))

def inducedArrows (F : RelFun C D) (e : i ≫ p = originalMap F ≫ j) (x y : C.Obj) :
    imageSpace i x y ⟶ imageSpace j (F.obj x) (F.obj y) :=
  sendMaps p _ _ (sends_original F e x y)

theorem chosen_square [Y.Quasicategory] (F : RelFun C D) (e : i ≫ p = originalMap F ≫ j)
    (k : quasiUnit C ≫ r = i) (l : quasiUnit D ≫ s = j) (x y : C.Obj) :
    Large.Path
      (quasiOnMaps F x y ≫ sendMaps s _ _ (sends_pair s l (F.obj x) (F.obj y)))
      (sendMaps r _ _ (sends_pair r k x y) ≫ inducedArrows F e x y) := by
  let _ := quasiUnit_mono C
  have c : quasiUnit C ≫ inducedQuasi F ≫ s = quasiUnit C ≫ r ≫ p := by
    rw [← Category.assoc, quasiUnit_natural, Category.assoc, l, ← Category.assoc (quasiUnit C),
      k, e]
  have t := Rectangular.over_original (isLocalization C) c
    (images_comp (sends_canonical F x y) (sends_pair s l (F.obj x) (F.obj y)))
    (images_comp (sends_pair r k x y) (sends_original F e x y)) (pair_in_image x y)
  change Large.Path
    (sendMaps (inducedQuasi F) _ _ (sends_canonical F x y) ≫ _)
    (_ ≫ sendMaps p _ _ (sends_original F e x y))
  erw [sendMaps_comp, sendMaps_comp]
  exact .rel _ _ t

end
end WeakUnits.Geometry.Localization
