module
public import Geometry.StrictMappingSquare
public import Geometry.IndependentTheorems

@[expose] public section

/-! # Naturality for all choices of strict comparison with the canonical model -/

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

/-- For strictly commuting units, the square commutes up to a simplicial
homotopy path in the fibre over the specified endpoints. -/
theorem readWith_natural [Y.Quasicategory] (F : RelFun C D)
    (e : i ≫ p = originalMap F ≫ j) (k : quasiUnit C ≫ r = i) (l : quasiUnit D ≫ s = j)
    (x y : C.Obj) :
    Large.Path (onHom F x y ≫ readWith s l (F.obj x) (F.obj y))
      (readWith r k x y ≫ inducedArrows F e x y) := by
  have a := Large.path_post
    (A := Tamsamani.fibre (CSS.presentation C) (endpoints x y))
    (B := Rectangular.mapData (pairAt (quasiUnit D) (F.obj x) (F.obj y)))
    (C := Rectangular.mapData (pairAt j (F.obj x) (F.obj y)))
    (readMapping_natural F x y)
    (sendMaps s _ _ (sends_pair s l (F.obj x) (F.obj y)))
  have b := Large.path_pre
    (A := Rectangular.mapData (pairAt (quasiUnit C) x y))
    (B := Rectangular.mapData (pairAt j (F.obj x) (F.obj y)))
    (C := Tamsamani.fibre (CSS.presentation C) (endpoints x y))
    (chosen_square F e k l x y) (readMapping x y)
  erw [Category.assoc,Category.assoc] at a
  unfold readWith
  erw [Category.assoc (readMapping x y)]
  exact .trans _ _ _ a b

theorem readWith_components [Y.Quasicategory] (F : RelFun C D)
    (e : i ≫ p = originalMap F ≫ j) (k : quasiUnit C ≫ r = i) (l : quasiUnit D ≫ s = j)
    (x y : C.Obj) (t : C.loc.Hom x y) :
    mapπ₀ (inducedArrows F e x y) (mapπ₀ (readWith r k x y) (wordComponents x y t)) =
      mapπ₀ (readWith s l (F.obj x) (F.obj y))
        (wordComponents (F.obj x) (F.obj y) (F.induced.map t)) := by
  erw [← SSet.mapπ₀_comp_apply, ← (readWith_natural F e k l x y).components,
    SSet.mapπ₀_comp_apply, wordComponents_map]

end
end WeakUnits.Geometry.Localization
