module
public import WeakUnits.PureFibreTests

@[expose] public section

/-! # Five fixed-boundary tests on the four-dimensional pure site -/

namespace WeakUnits.Theta.Indexed
open Site Ordinary Cells Cells.Native.FourNerve
open Rewriting.Construction.Tower.Replacement
open Positive Positive.PureSite
open Pasting (KanObject HEquiv)
noncomputable section

open Cells.Native Cells.Native.Levels

namespace Classified
open Pasting (Simp Map SimpIso)
open Pasting.Arc (fibre Covers Separates Rel to_fibre from_fibre)
open Pasting.Coordinates (joint)
variable {K L P Q : Simp} {I : Type} {s : Prop} {n m : Nat}

open CellLevel
open Fold (small large)
open AtThree (leg₁ leg₂ leg₃)
open Native.String (point)

theorem of_components {n : Nat} (L : CellLevel n) {D : Four.{0}}
    (Z : Pre (siteCat (n+1))) (v : NatMap (L.hi.nerve D) (Z.level 0)) (w : L.wall D)
    (h : Function.Surjective (L.componentOf Z v w))
    (b : s → Function.Injective (L.componentOf Z v w))
    {z} {u : (L.layer D).X w → (Z.obj (peak (n+1))).obj 0}
    (e : L.target Z v w = z) (g : ∀ x, v.app (L.disk ⟨w,x⟩) = u x) :
    Census s (L.faces Z) z u := by
  subst z
  exact Census.of_lists (l := L.vertexOf Z v w)
    ⟨fun y => h ((L.cellSpace Z v w).cls y),fun k _ _ i => b k i⟩ g

variable {D : Four.{0}} {Z : Pre (siteCat 4)} (v : AtThree.FullLabels D Z)

abbrev leg₀ (x : D.O) := v.app (x := small (Disks.pair 4 0)) (point (first D) x)
abbrev leg₄ {w} (x : D.four.X w) := v.app (x := large (Disks.pair 4 3)) (j₄ D x)

theorem read_object (x : D.O) : (lab₀ v).app (x := peak 0) x = leg₀ v x := by
  apply congrArg (@v.app (small (Disks.pair 4 0)))
  exact Native.String.ext (fun _ _ => rfl) (fun i => Fin.elim0 i)

variable (c : ComponentComparison v)
include c

theorem read₀ : Lists (K := Z.obj (small (Disks.pair 4 0))) False (leg₀ v) := by
  refine ⟨?_,fun k => k.elim⟩
  intro y
  obtain ⟨t,e⟩ := (componentComparison_iff.mp c).objects y
  exact ⟨t,(congrArg ((low₀ Z).obj (peak 0)).cls (read_object v t)).symm.trans e⟩

theorem read₁ (w : (Cells.objects D.O).Ends) :
    Census False (FixedCells.pair (Disks.pair 4 0) Z)
      (leg₀ v w.src,leg₀ v w.tgt) (fun x : D.one.X w => leg₁ v x) := by
  rw [← lower₁]
  exact of_components at₁ (Presents.lower₁ Z) (lab₁ v) w (c.one w) (fun k => k.elim)
    (Prod.ext (read_object v w.src) (read_object v w.tgt))
    (fun x => (label₁ (v := v) x).trans (AtThree.read_edge v x))

theorem read₂ (w : D.one.Ends) :
    Census False (FixedCells.pair (Disks.pair 4 1) Z)
      (leg₁ v w.src,leg₁ v w.tgt) (fun x : D.two.X w => leg₂ v x) := by
  rw [← lower₂]
  exact of_components at₂ (Presents.lower₂ Z) (lab₂ v) w (c.two w) (fun k => k.elim)
    (Prod.ext ((label₁ (v := v) w.src).trans (AtThree.read_edge v w.src))
      ((label₁ (v := v) w.tgt).trans (AtThree.read_edge v w.tgt)))
    (fun x => (label₂ (v := v) x).trans (AtThree.read_plane v x))

theorem read₃ (w : D.two.Ends) :
    Census False (FixedCells.pair (Disks.pair 4 2) Z)
      (leg₂ v w.src,leg₂ v w.tgt) (fun x : D.three.X w => leg₃ v x) := by
  rw [← lower₃]
  exact of_components at₃ (Presents.lower₃ Z) (lab₃ v) w (c.three w) (fun k => k.elim)
    (Prod.ext ((label₂ (v := v) w.src).trans (AtThree.read_plane v w.src))
      ((label₂ (v := v) w.tgt).trans (AtThree.read_plane v w.tgt)))
    (fun x => AtThree.read_cube v x)

theorem read₄ (w : D.three.Ends) :
    Census True (FixedCells.pair (Disks.pair 4 3) Z)
      (leg₃ v w.src,leg₃ v w.tgt) (fun x : D.four.X w => leg₄ v x) :=
  of_components at₄ Z v w (c.four_surjective w) (fun _ => c.four_injective w)
    (Prod.ext (AtThree.read_cube v w.src) (AtThree.read_cube v w.tgt)) (fun _ => rfl)

end Classified

end
end WeakUnits.Theta.Indexed
