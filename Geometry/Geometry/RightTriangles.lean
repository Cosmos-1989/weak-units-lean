module
public import Geometry.HornFaces
public import Geometry.QuasiHomotopyCategory

@[expose] public section

/-! # Edge and triangle lifting for right fibrations -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open SSet.HomotopyCategory (homMk)
variable {a b c : X _⦋0⦌}

theorem comp_iff [X.Quasicategory] {f : X.Edge a b} {g : X.Edge b c} {h : X.Edge a c} :
    Nonempty (Edge.CompStruct f g h) ↔ homMk f ≫ homMk g = homMk h := by
  refine ⟨fun ⟨t⟩ => HomotopyCategory.homMk_comp_homMk t, fun e => ?_⟩
  have r := congrArg (SimplicialHo.edgeModel ((truncation 2).obj X)).functor.map e
  erw [Functor.map_comp, SimplicialHo.edgeModel_map f.toTruncated,
    SimplicialHo.edgeModel_map g.toTruncated, SimplicialHo.edgeModel_map h.toTruncated] at r
  exact ⟨Edge.CompStruct.ofTruncated (Truncated.Edge.CompStruct.nonempty_iff.mpr r).some⟩

theorem RightFib.edge (d : RightFib p) (x : X _⦋0⦌) (y : Y _⦋1⦌)
    (e : p.app _ x = Y.δ 0 y) :
    ∃ z : X _⦋1⦌, p.app _ z = y ∧ X.δ 0 z = x := by
  obtain ⟨z,l,r⟩ := d (i := (1 : Fin 2)) (by decide) (fun _ _ => x) trivial y (by
    intro j hj
    fin_cases j
    · exact e
    exact (hj rfl).elim)
  exact ⟨z,l,r 0 (by decide)⟩

theorem RightFib.triangle (d : RightFib p) (f : X.Edge b c) (g : X.Edge a c)
    (y : Y _⦋2⦌) (u : p.app _ f.edge = Y.δ 0 y) (v : p.app _ g.edge = Y.δ 1 y) :
    ∃ w : X.Edge a b, p.app _ w.edge = Y.δ 2 y ∧ Nonempty (Edge.CompStruct w f g) := by
  let z : Faces X (2 : Fin 3) := fun i _ => if i = 0 then f.edge else g.edge
  have t : Compatible z := by
    apply compatible.mpr
    intro i j hi hj e
    have l : ∀ (i j : Fin 3), i ≠ 2 → j ≠ 2 → i < j → i = 0 ∧ j = 1 := by decide
    obtain ⟨rfl,rfl⟩ := l i j hi hj e
    exact f.tgt_eq.trans g.tgt_eq.symm
  obtain ⟨q,l,r⟩ := d (i := (2 : Fin 3)) (by decide) z t y (by
    intro j hj
    fin_cases j
    · exact u
    · exact v
    exact (hj rfl).elim)
  have d₀ : X.δ 0 q = f.edge := r 0 (by decide)
  have d₁ : X.δ 1 q = g.edge := r 1 (by decide)
  have s : X.δ 1 (X.δ 2 q) = a := by
    refine (X.δ_comp_δ_apply (i := 1) (j := 1) (by decide) q).trans ?_
    exact (congrArg (X.δ 1) d₁).trans g.src_eq
  have t' : X.δ 0 (X.δ 2 q) = b := by
    refine (X.δ_comp_δ_apply (i := 0) (j := 1) (by decide) q).trans ?_
    exact (congrArg (X.δ 1) d₀).trans f.src_eq
  exact ⟨Edge.mk _ s t', (SSet.δ_naturality_apply p 2 q).trans (congrArg (Y.δ 2) l),
    ⟨Edge.CompStruct.mk q rfl d₀ d₁⟩⟩

end
end WeakUnits.Geometry.Joyal
