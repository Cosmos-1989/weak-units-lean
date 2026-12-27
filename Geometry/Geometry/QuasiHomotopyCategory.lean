module
public import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory
public import Mathlib.AlgebraicTopology.Quasicategory.StrictSegal
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.CategoryTheory.IsoCat

@[expose] public section

/-! # The single-edge and path presentations of the homotopy category -/

namespace WeakUnits.Geometry.SimplicialHo
open CategoryTheory Opposite SSet
open scoped Simplicial
noncomputable section
universe u
variable {K : SSet.{u}} {x y z : K _⦋0⦌}

open SimplicialObject.Truncated
set_option backward.isDefEq.respectTransparency.types false in
open SSet.Truncated in
/-- The comparison identifies the images of each edge. -/
def edgeModel (A : SSet.Truncated.{u} 2) [A.Quasicategory₂] :
    IsoCat A.HomotopyCategory A.HomotopyCategory₂ where
  functor := Truncated.HomotopyCategory.lift
    (fun x => HomotopyCategory₂.mk x) (fun e => HomotopyCategory₂.homMk e)
    (fun x => HomotopyCategory₂.homMk_id (.mk x)) (fun h => h.homotopyCategory₂_fac)
  inverse := HomotopyCategory₂.desc
    (fun x => Truncated.HomotopyCategory.mk x) (fun e => Truncated.HomotopyCategory.homMk e)
    Truncated.HomotopyCategory.homMk_id (fun h => Truncated.HomotopyCategory.homMk_comp_homMk h)
  unit_eq := by
    refine Truncated.HomotopyCategory.functor_ext (fun _ => rfl) ?_
    intro x y e
    erw [Functor.id_map,Functor.comp_map,Truncated.HomotopyCategory.lift_map_homMk,
      HomotopyCategory₂.desc_map_homMk,eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  counit_eq := by
    refine HomotopyCategory₂.functor_ext (fun _ => rfl) ?_
    intro x y e
    simp only [Functor.comp_map,Functor.id_map]
    erw [HomotopyCategory₂.desc_map_homMk,
      Truncated.HomotopyCategory.lift_map_homMk,eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]

theorem edgeModel_map {A : SSet.Truncated.{u} 2} [A.Quasicategory₂]
    {v w : A _⦋0⦌₂} (a : A.Edge v w) :
    (edgeModel A).functor.map (Truncated.HomotopyCategory.homMk a) =
      Truncated.HomotopyCategory₂.homMk a := by
  unfold edgeModel
  dsimp only
  erw [Truncated.HomotopyCategory.lift_map_homMk]

theorem single [K.Quasicategory] :
    Function.Surjective (HomotopyCategory.homMk (X := K) (x := x) (y := y)) := by
  let e := edgeModel ((truncation 2).obj K)
  intro f
  obtain ⟨a,h⟩ := Truncated.HomotopyCategory₂.homMk_surjective (e.functor.map f)
  refine ⟨Edge.ofTruncated a, e.functor.map_injective ?_⟩
  exact (edgeModel_map a).trans h

theorem eq_of_comp [K.IsStrictSegal] {a : Edge x y} {b : Edge y z} {c d : Edge x z}
    (h : a.CompStruct b c) (k : a.CompStruct b d) : c = d := by
  have e : h.simplex = k.simplex := by
    apply (IsStrictSegal.segal (X := K) 2).1
    apply SSet.Path.ext'
    intro i
    fin_cases i
    · erw [spine_arrow,spine_arrow,SimplexCategory.mkOfSucc_zero_eq_δ]
      exact h.d₂.trans k.d₂.symm
    erw [spine_arrow,spine_arrow,SimplexCategory.mkOfSucc_one_eq_δ]
    exact h.d₀.trans k.d₀.symm
  exact Edge.ext (h.d₁.symm.trans ((congrArg (K.δ 1) e).trans k.d₁))

theorem edge_bijective [K.IsStrictSegal] :
    Function.Bijective (HomotopyCategory.homMk (X := K) (x := x) (y := y)) := by
  refine ⟨?_,single⟩
  intro a b h
  let e := edgeModel ((truncation 2).obj K)
  have t := congrArg (fun g => e.functor.map g) h
  have l : Truncated.HomotopyCategory₂.homMk a.toTruncated =
      Truncated.HomotopyCategory₂.homMk b.toTruncated :=
    (edgeModel_map a.toTruncated).symm.trans (t.trans (edgeModel_map b.toTruncated))
  obtain ⟨w⟩ := Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicL.mp l
  exact eq_of_comp (Edge.CompStruct.compId a) (Edge.CompStruct.ofTruncated w)

end
end WeakUnits.Geometry.SimplicialHo
