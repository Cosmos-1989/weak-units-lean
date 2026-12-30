module
public import WeakUnits.UniversalFillingRules

@[expose] public section

/-! # Natural extensions on arbitrary free computads -/
namespace WeakUnits.Theta.GlobularTest
open Site Collapse Rewriting.Computad Rewriting.FreeTower
noncomputable section
open Rewriting.Unmarked Cellular
theorem simultaneous : Simultaneous HorizontalScreen.row faces₁ faces₂ faces₃ := by
  intro T h Y U V j
  have k := local_iff.mp h
  let a := Shapes.relative (P := shapes₁) (fun i => tested₁ i) k j
  let b := Shapes.relative (P := shapes₂) (fun i => tested₂ i) k j
  let c := Shapes.relative (P := shapes₃) (fun i => tested₃ i) k j
  exact ⟨rules a b c,fun _ _ _ => natural_rules a b c⟩

/-- The same sequence of sites and globes gives pasting, unique
active lifts and simultaneous relative extensions at all three stages. -/
theorem natural_attachments :
    ∃ (C : Nat → Cat) (S : ∀ n, Support (C n))
      (w : ∀ n, Coordinates (S n) (S (n+1))),
      (∀ x : (C 0).Obj, x = (C 0).pt) ∧ (S 0).globe (C 0).pt ∧
      (∀ {x y} (f : (C 0).hom x y), (S 0).active f ∧ (S 0).inert f) ∧
      (∀ n, (C (n+1)).pt = (w n).form (columnRow (C n).pt 0)) ∧
      let susp := fun (n : Nat) (x : (C n).Obj) => (w n).form (columnRow x 1)
      let y := susp 3 (C 3).pt
      let x := susp 2 (C 2).pt
      let u := susp 3 (susp 2 (susp 1 (C 1).pt))
      ∃ (d : GlobeFaces (S 4) (C 4).pt y)
        (f : GlobeFaces (S 4) y (susp 3 x)) (g : GlobeFaces (S 4) (susp 3 x) u)
        (r : ThreeColumns (w 3) x), Tower r d f g ∧ UniqueLifts r d f g ∧ Simultaneous r d f g := by
  exact ⟨theta,Support.thetaSystem,coordinates,fun _ => rfl,trivial,
    fun _ => ⟨trivial,trivial⟩,fun _ => rfl,faces₁,faces₂,faces₃,
    HorizontalScreen.row,Rewriting.IntrinsicTower.tower,unique_lifts,simultaneous⟩

end
end WeakUnits.Theta.GlobularTest
