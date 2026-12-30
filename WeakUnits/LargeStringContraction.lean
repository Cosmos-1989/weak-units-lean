module
public import WeakUnits.FiniteStringContraction

@[expose] public section

/-! # Common refinements from substitution to a fixed string -/
namespace WeakUnits.Cells.Plane.Tiling
open Native Band Panel
variable {O : Type} {U : Layer (objects O).next} {G K : U.Ends → Type}
    {x y z : Tile G} {r : Tile K} {n : Nat} {f : Subst G K}
noncomputable section
open FreeSource

theorem substantial (D : Widths U) (h : Seamless x) (b : 2 ≤ number D x) :
    Nonempty (Division x) := by
  have v : ¬ (letters₂ G).generated (disk x) := by
    intro w
    have q : area x = 1 := area_generated.mp w
    have t := Slide.nontrivial D x
    omega
  obtain ⟨u,_⟩ := connected₂ G _ v
  exact ⟨(Slide.source (p := disk x) h).obj u⟩

theorem strings (D : Widths U) (s : Slide f x) (h : Seamless x) (b : 2 ≤ number D x) :
    ∃ c : StringOf (f.act x), Steps x (f.act x) (area x + 1) (replace f) (fun _ => c) := by
  obtain ⟨d⟩ := substantial D h b
  exact ⟨_,bounded s d⟩

end
end WeakUnits.Cells.Plane.Tiling
