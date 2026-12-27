module
public import WeakUnits.CellFibreMap

@[expose] public section

/-! # Comparison of the two middle fibre tests with the rectangular restriction -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native Cells.Native.Levels
open Positive Positive.PureSite
open Pasting (Simp Map)
open Pasting.Arc (atEnd fibre Rel to_fibre from_fibre)
open Pasting.Coordinates (joint)
open CellLevel
noncomputable section
variable {A : Four.{0}} {Z : Pre (siteCat 4)} {v : AtThree.FullLabels A Z}

theorem CellLevel.covers_pair {n : Nat} (L : CellLevel n) (Y : Pre (siteCat (n+1)))
    (b : NatMap (L.hi.nerve A) (Y.level 0)) (w : L.wall A)
    (h : Function.Surjective (L.componentOf Y b w))
    {z} {l : (L.layer A).X w → (Y.obj (peak (n+1))).obj 0}
    (e : L.target Y b w = z) (g : ∀ x, b.app (L.disk ⟨w,x⟩) = l x) :
    FixedCells.Covers (L.faces Y) z l := by
  subst z
  exact FixedCells.of_surjective (L.vertexOf Y b w) g h

/-- In the middle degrees the full boundary and the rectangular pair of
faces give exactly the same component tests. -/
theorem middle_iff :
    AtThree.Coverage v ↔
      (∀ w, Function.Surjective (at₂.componentOf (Presents.lower₂ Z) (lab₂ v) w)) ∧
      (∀ w, Function.Surjective (at₃.componentOf (Presents.lower₃ Z) (lab₃ v) w)) := by
  constructor
  · intro c
    exact ⟨(at₂.full_iff _ _).mp (planes c),(at₃.full_iff _ _).mp (cubes c)⟩
  rintro ⟨p,q⟩
  constructor
  · intro w
    rw [FixedCells.plane]
    refine at₂.covers_pair (Presents.lower₂ Z) (lab₂ v) w (p w) (Prod.ext ?_ ?_) ?_
    · exact (label₁ (v := v) w.src).trans (AtThree.read_edge v w.src)
    · exact (label₁ (v := v) w.tgt).trans (AtThree.read_edge v w.tgt)
    · intro t
      exact (label₂ (v := v) t).trans (AtThree.read_plane v t)
  intro w
  rw [FixedCells.cube]
  refine at₃.covers_pair (Presents.lower₃ Z) (lab₃ v) w (q w) (Prod.ext ?_ ?_) ?_
  · exact (label₂ (v := v) w.src).trans (AtThree.read_plane v w.src)
  · exact (label₂ (v := v) w.tgt).trans (AtThree.read_plane v w.tgt)
  · intro t
    exact AtThree.read_cube v t

end
end WeakUnits.Theta.Indexed
