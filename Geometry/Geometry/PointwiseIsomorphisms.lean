module
public import Geometry.DiagramTransposition

@[expose] public section

/-! # An edge in a functor quasicategory is invertible exactly when all its components are -/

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

def sole (X : SSet.{u}) : X ⟶ 𝟙_ SSet where
  app _ := ↾fun _ => PUnit.unit
  naturality _ _ _ := rfl

theorem transpose_stay (g : Y ⟶ X) :
    transpose (Δ[1] ◁ g ≫ Inv.stay X) = sole _ ≫ curry' g := by
  unfold transpose curry'
  rw [← curry_natural_left]
  rfl

theorem stay_iso (g : Y ⟶ X) (a : (Δ[1] : SSet.{u}) _⦋1⦌) :
    IsoEdge (X := diagrams Y X) ((transpose (Δ[1] ◁ g ≫ Inv.stay X)).app _ a) := by
  rw [transpose_stay]
  exact IsoEdge.map (isoEdge_id (X := 𝟙_ SSet.{u}) PUnit.unit) (curry' g)

theorem transpose_iso [X.Quasicategory] (f : Δ[1] ⊗ Y ⟶ X) (h : Good f)
    (a : (Δ[1] : SSet.{u}) _⦋1⦌) :
    IsoEdge (X := diagrams Y X) ((transpose f).app _ a) := by
  have d := related_transpose (Inv.from_start (Inv.name f h))
  rw [Inv.path_pre,Inv.constant,Inv.path_name,Inv.path_name] at d
  exact (related_iff_isoEdge d a).mp (stay_iso _ _)

def evaluate (X : SSet.{u}) (y : Y _⦋0⦌) : diagrams Y X ⟶ X :=
  (λ_ _).inv ≫ pointIn y ▷ _ ≫ (ihom.ev Y).app X

theorem component (t : Δ[1] ⟶ diagrams Y X) (y : Y _⦋0⦌) :
    atPoint (untranspose t) y =
      (evaluate X y).app _ (t.app _ (SSet.yonedaEquiv (𝟙 Δ[1]))) := by
  rw [untranspose,uncurry_eq]
  have e : (pointIn y).app _ PUnit.unit = y :=
    (SSet.unitHomEquiv Y).apply_symm_apply y
  have d := SSet.σ_naturality_apply (n := 0) (pointIn y) 0 PUnit.unit
  rw [e] at d
  exact congrArg (((ihom.ev Y).app X).app (op ⦋1⦌))
    (Prod.ext (x := (Y.σ 0 y,t.app _ (SSet.yonedaEquiv (𝟙 Δ[1]))))
      (y := ((pointIn y).app (op ⦋1⦌) PUnit.unit,t.app _ (SSet.yonedaEquiv (𝟙 Δ[1]))))
      d.symm rfl)

theorem good_iff [X.Quasicategory] (f : Δ[1] ⊗ Y ⟶ X) :
    Good f ↔ IsoEdge (X := diagrams Y X) (SSet.yonedaEquiv (transpose f)) := by
  constructor
  · intro h
    exact transpose_iso f h (SSet.yonedaEquiv (𝟙 Δ[1]))
  intro h y
  rw [← untranspose_back f,component]
  exact h.map _

theorem pointwise [X.Quasicategory] (t : (diagrams Y X) _⦋1⦌) :
    IsoEdge (X := diagrams Y X) t ↔
      ∀ y : Y _⦋0⦌, IsoEdge (X := X) ((evaluate X y).app _ t) := by
  refine ⟨fun h _ => h.map _,fun h => ?_⟩
  let f := SSet.yonedaEquiv.symm t
  have g : Good (untranspose f) := by
    intro y
    rw [component,SSet.yonedaEquiv_symm_app_id]
    exact h y
  have e := (good_iff _).mp g
  rw [transpose_back,show SSet.yonedaEquiv f = t from SSet.yonedaEquiv.apply_symm_apply t] at e
  exact e

theorem componentwise [X.Quasicategory] {a b : (diagrams Y X) _⦋0⦌}
    (e : (diagrams Y X).Edge a b) :
    IsIso (homMk e) ↔ ∀ y : Y _⦋0⦌, IsIso (homMk (e.map (evaluate X y))) :=
  (isIso_iff e).trans ((pointwise e.edge).trans
    (forall_congr' fun y => (isIso_iff (e.map (evaluate X y))).symm))

end
end WeakUnits.Geometry.Joyal
