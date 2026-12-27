module
public import Geometry.PointwiseIsomorphisms
public import Geometry.CategoricalCriterion

@[expose] public section

/-! # A compatible family of invertible edges extends to a family of coherent isomorphisms -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open MonoidalCategory MonoidalClosed
variable {P : X _⦋0⦌ → Prop}

open SimplicialHo

open SSet.HomotopyCategory (homMk)
open Joyal.Prism (atPoint endAt Good)

def arrow : Δ[1] ⟶ interval.{u} := SSet.yonedaEquiv.symm (arc 0 1).edge

theorem arrow_end (X : SSet.{u}) (i : Fin 2) :
    endAt X i ≫ arrow ▷ X = atBit X i := by
  apply SSet.hom_ext
  intro k
  apply ConcreteCategory.hom_ext
  intro z
  change (arrow.app _ (Large.encode (Prism.stamp i k.unop.len)),z) =
    ((⟨fun _ => i⟩ : interval.obj k),z)
  refine Prod.ext ?_ rfl
  apply ULift.ext
  funext l
  fin_cases i <;> rfl

theorem iso_arc (i j : Fin 2) : IsoEdge (X := interval.{u}) (arc i j).edge :=
  (isIso_iff _).mp (bitIso i j).isIso_hom

theorem arrow_good (t : interval ⊗ Y ⟶ X) : Good (arrow ▷ Y ≫ t) := by
  intro y
  let w : interval ⟶ X := (ρ_ _).inv ≫ interval ◁ pointIn y ≫ t
  have v : (pointIn y).app _ PUnit.unit = y := (SSet.unitHomEquiv Y).apply_symm_apply y
  have d := SSet.σ_naturality_apply (n := 0) (pointIn y) 0 PUnit.unit
  rw [v] at d
  have q : atPoint (arrow ▷ Y ≫ t) y = w.app _ (arc 0 1).edge :=
    congrArg (t.app _) (Prod.ext (x := (arrow.app _ (SSet.yonedaEquiv (𝟙 Δ[1])),Y.σ 0 y))
      (y := ((arc 0 1).edge,(pointIn y).app (op ⦋1⦌) PUnit.unit))
      (SSet.yonedaEquiv_symm_app_id _) d.symm)
  rw [q]
  exact (iso_arc 0 1).map w

theorem transpose_injective {a b : X ⊗ Y ⟶ Z} (e : transpose a = transpose b) : a = b :=
  (untranspose_back a).symm.trans ((congrArg untranspose e).trans (untranspose_back b))

theorem coherent_lift [X.Quasicategory] (i : Y ⟶ Z) [Mono i]
    (t : interval ⊗ Y ⟶ X) (f : Δ[1] ⊗ Z ⟶ X)
    (e : arrow ▷ Y ≫ t = Δ[1] ◁ i ≫ f) (h : Good f) :
    ∃ T : interval ⊗ Z ⟶ X, arrow ▷ Z ≫ T = f ∧ interval ◁ i ≫ T = t := by
  have w := congrArg transpose e
  rw [transpose_pre,transpose_restrict] at w
  let a := edgeOf (X := diagrams Z X) (SSet.yonedaEquiv (transpose f))
  have q : IsIso (homMk a) := (good_iff f).mp h
  have b : ((pre i).app X).app _ a.edge = (transpose t).app _ (arc 0 1).edge := by
    have r := congrArg (fun g => g.app _ (SSet.yonedaEquiv (𝟙 Δ[1]))) w.symm
    change ((pre i).app X).app _ a.edge =
      (transpose t).app _ (arrow.app _ (SSet.yonedaEquiv (𝟙 Δ[1]))) at r
    rw [arrow,SSet.yonedaEquiv_symm_app_id] at r
    exact r
  obtain ⟨s,l,r⟩ := extend_over (p := (pre i).app X) a q (transpose t) b
  refine ⟨untranspose s,transpose_injective ?_,transpose_injective ?_⟩
  · rw [transpose_pre,transpose_back]
    apply SSet.yonedaEquiv.injective
    change s.app _ (arrow.app _ (SSet.yonedaEquiv (𝟙 Δ[1]))) = a.edge
    rw [arrow,SSet.yonedaEquiv_symm_app_id,l]
  rw [transpose_restrict,transpose_back,r]

end
end WeakUnits.Geometry.Joyal
