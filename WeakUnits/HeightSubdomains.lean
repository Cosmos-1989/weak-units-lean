module
public import WeakUnits.PrescribedFullLabels
public import WeakUnits.AllSubdomains

@[expose] public section

/-! # Every subpresheaf on a free source occurs at its generating height -/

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

variable (R : Pre (siteCat 4))

theorem on_one (E : (objects O).Ends → Type) :
    Function.Surjective (height₁ R E).part := by
  intro Q₄
  obtain ⟨Q₃,rfl⟩ := onto (T := R) (slice₃ (free₁ E))
    (emptyEnd _) (emptyEnd _) (empty₄ (P := free₁ E) (fun _ t => nomatch t)) Q₄
  obtain ⟨Q₂,rfl⟩ := onto (T := Presents.lower₃ R) (slice₂ (free₁ E))
    (emptyEnd _) (emptyEnd _) (empty₃ (P := free₁ E) (fun _ t => nomatch t)) Q₃
  obtain ⟨Q₁,rfl⟩ := onto (T := Presents.lower₂ R) (slice₁ (free₁ E))
    (emptyEnd _) (emptyEnd _) (empty₂ (P := free₁ E) (fun _ t => nomatch t)) Q₂
  exact ⟨Q₁,rfl⟩

theorem on_two (G : (PathCode.paths E).Ends → Type) :
    Function.Surjective (height₂ R G).part := by
  intro Q₄
  obtain ⟨Q₃,rfl⟩ := onto (T := R) (slice₃ (free₂ G))
    (emptyEnd _) (emptyEnd _) (empty₄ (P := free₂ G) (fun _ t => nomatch t)) Q₄
  obtain ⟨Q₂,rfl⟩ := onto (T := Presents.lower₃ R) (slice₂ (free₂ G))
    (emptyEnd _) (emptyEnd _) (empty₃ (P := free₂ G) (fun _ t => nomatch t)) Q₃
  exact ⟨Q₂,rfl⟩

theorem on_three (K : (free (PathCode.paths E).next G).Ends → Type) :
    Function.Surjective (height₃ R K).part := by
  intro Q₄
  obtain ⟨Q₃,rfl⟩ := onto (T := R) (slice₃ (free₃ K))
    (emptyEnd _) (emptyEnd _) (empty₄ (P := free₃ K) (fun _ t => nomatch t)) Q₄
  exact ⟨Q₃,rfl⟩

end
end WeakUnits.Theta.Positive.PureSite.Extension
