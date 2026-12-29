module
public import WeakUnits.PrescribedFullLabels

@[expose] public section

/-! # Relative comparison on the single pure four-dimensional site, including every closed family -/

namespace WeakUnits.Theta.Positive.PureSite.Extension
open Site Collapse
noncomputable section
open Cells Cells.Native Cells.Native.Levels Cells.Native.Diagram
open Cells.Native.FreeSource
open Indexed Cells.Plane Cells.Plane.Comparison
variable {n : Nat} {N : System initial.{0} (site n)} {M : System initial.{0} (site (n+1))}
    {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
    {K : (free (PathCode.paths E).next G).Ends → Type}
    {P : Four.{0}} {R : Pre (siteCat 4)}
variable {A : Fin 2 → Four.{0}} (b : ∀ j, AtThree.FullLabels (A j) R)

variable {T : Pre (theta 4)} (u : Presents T R)
    (k : Outer.CompleteSegal T) (z : Rect.Multi.Top T)
include k z

theorem theorem_11_2 (c : ∀ j, PureRows.Comparison u (b j)) :
    (∀ {O : Type} {E : (objects O).Ends → Type} (a : ∀ j, StrictMap (free₁ E) (A j)),
      Comparison (letters₁ E) (height₁ R E) (endpoints b a)) ∧
    (∀ {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
      (a : ∀ j, StrictMap (free₂ G) (A j)),
      Comparison (letters₂ G) (height₂ R G) (endpoints b a)) ∧
    ∀ {O : Type} {E : (objects O).Ends → Type} {G : (PathCode.paths E).Ends → Type}
      {K : (free (PathCode.paths E).next G).Ends → Type}
      (a : ∀ j, StrictMap (free₃ K) (A j)),
      Comparison (letters₃ K) (height₃ R K) (endpoints b a) := by
  obtain ⟨s,t,r⟩ := PureRows.comparison_paths u k z b c
  exact ⟨fun a => lift _ _ u.fibrant (s a) _ (from_one b a),
    fun a => lift _ _ u.fibrant (t a) _ (from_two b a),
    fun a => lift _ _ u.fibrant (r a) _ (from_three b a)⟩

end
end WeakUnits.Theta.Positive.PureSite.Extension
