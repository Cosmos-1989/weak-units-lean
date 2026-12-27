module
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

@[expose] public section

/-! # Relative horn lifting in face coordinates -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

abbrev Faces (X : SSet.{u}) {n : ℕ} (i : Fin (n+2)) :=
  ∀ (j : Fin (n+2)), j ≠ i → X _⦋n⦌

def Compatible (a : Faces X i) : Prop :=
  horn.IsCompatible (i := i) fun j hj => yonedaEquiv.symm (a j hj)

theorem compatible {i : Fin (n+3)} {a : Faces X i} :
    Compatible a ↔ ∀ (j k : Fin (n+3)) (hj : j ≠ i) (hk : k ≠ i) (e : j < k),
      X.δ (k.pred (Fin.ne_zero_of_lt e)) (a j hj) =
      X.δ (j.castPred (Fin.ne_last_of_lt e)) (a k hk) := by
  simp only [Compatible, horn.isCompatible_iff, stdSimplex.δ_comp_yonedaEquiv_symm,
    Equiv.apply_eq_iff_eq]

def read (f : (Λ[n+1,i] : SSet) ⟶ X) : Faces X i :=
  fun j hj => yonedaEquiv (horn.ι i j hj ≫ f)

theorem read_ok (f : (Λ[n+1,i] : SSet) ⟶ X) : Compatible (read f) := by
  simp only [Compatible, read, Equiv.symm_apply_apply]
  exact horn.IsCompatible.of_hom f

theorem write {a : Faces X i} (e : Compatible a) :
    ∃ f : (Λ[n+1,i] : SSet) ⟶ X, read f = a := by
  obtain ⟨f,h⟩ := horn.IsCompatible.exists_desc e
  exact ⟨f,funext fun j => funext fun hj => by unfold read; rw [h j hj,Equiv.apply_symm_apply]⟩

theorem face_square (f : (Λ[n+1,i] : SSet) ⟶ X) (g : Δ[n+1] ⟶ Y) (p : X ⟶ Y) :
    f ≫ p = Λ[n+1,i].ι ≫ g ↔
      ∀ j hj, p.app _ (read f j hj) = Y.δ j (yonedaEquiv g) := by
  have h (j : Fin (n+2)) (hj : j ≠ i) :
      horn.ι i j hj ≫ f ≫ p = horn.ι i j hj ≫ Λ[n+1,i].ι ≫ g ↔
        p.app _ (read f j hj) = Y.δ j (yonedaEquiv g) := by
    rw [horn.ι_ι_assoc, ← Category.assoc, ← yonedaEquiv.injective.eq_iff,
      yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp]
    rfl
  exact ⟨fun e j hj => (h _ hj).mp (by rw [e]),
    fun e => horn.hom_ext' fun j hj => (h _ hj).mpr (e _ hj)⟩

def LiftAt (p : X ⟶ Y) {n : ℕ} (i : Fin (n+2)) : Prop :=
  ∀ (a : Faces X i), Compatible a → ∀ y : Y _⦋n+1⦌,
    (∀ j hj, p.app _ (a j hj) = Y.δ j y) →
    ∃ x : X _⦋n+1⦌, p.app _ x = y ∧ ∀ j hj, X.δ j x = a j hj

theorem faces_eq (f : (Λ[n+1,i] : SSet) ⟶ X) (g : Δ[n+1] ⟶ X) :
    Λ[n+1,i].ι ≫ g = f ↔ ∀ j hj, X.δ j (yonedaEquiv g) = read f j hj := by
  have t := face_square f g (𝟙 X)
  rw [Category.comp_id] at t
  exact ⟨fun e j hj => (t.mp e.symm _ hj).symm,
    fun e => (t.mpr fun j hj => (e _ hj).symm).symm⟩

theorem lift_iff : LiftAt p i ↔ HasLiftingProperty Λ[n+1,i].ι p := by
  constructor
  · intro h
    constructor
    intro f g w
    obtain ⟨x,b,e⟩ := h _ (read_ok f) (yonedaEquiv g) ((face_square f g p).mp w.w)
    refine ⟨⟨yonedaEquiv.symm x, (faces_eq f _).mpr ?_, ?_⟩⟩
    · rwa [Equiv.apply_symm_apply]
    rw [yonedaEquiv_symm_comp,b,Equiv.symm_apply_apply]
  intro h a e y b
  obtain ⟨f,rfl⟩ := write e
  let g : Δ[n+1] ⟶ Y := yonedaEquiv.symm y
  have k : yonedaEquiv g = y := yonedaEquiv.apply_symm_apply _
  have sq : CommSq f Λ[n+1,i].ι p g := ⟨(face_square f g p).mpr (by rwa [k])⟩
  exact ⟨yonedaEquiv sq.lift, (yonedaEquiv_comp _ _).symm.trans
    ((congrArg (fun t => yonedaEquiv t) sq.fac_right).trans k),
    (faces_eq f _).mp sq.fac_left⟩

def RightFib (p : X ⟶ Y) := ∀ {n : ℕ} {i : Fin (n+2)}, 0 < i → LiftAt p i

theorem RightFib.inner (h : RightFib p) : InnerFibration p := by
  constructor
  rintro _ _ _ ⟨i,l,r⟩
  exact lift_iff.mp (h l)

theorem inner_lifts [InnerFibration p] (l : 0 < i) (r : i < Fin.last (n+1)) :
    LiftAt p i :=
  lift_iff.mpr (mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions l r))

end
end WeakUnits.Geometry.Joyal
