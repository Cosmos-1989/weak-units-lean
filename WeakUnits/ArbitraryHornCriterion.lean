module
public import WeakUnits.HornFibrationExtension
public import WeakUnits.VerticalLifting

@[expose] public section

/-! # The Kan fibration criterion over every simplicial set -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}

/-- Every small horn fibration is obtained, up to a fibrewise
isomorphism, from a fibration over a Kan classifier. -/
theorem arbitrary {p : Map X Y} (h : Fills p) : KanFibration p :=
  recover (one p _ (simple_separates p)) (all_labels (room X)) h

theorem criterion (p : Map X Y) : KanFibration p ↔ Fills p :=
  ⟨fills,arbitrary⟩

theorem lift_mono {p : Map X Y} (h : Fills p) {i : Map B C}
    (m : ∀ n, Function.Injective (@i.app n)) (v : Theta.VerticalTest i)
    (a : Map B X) (b : Map C Y) (e : a.thenMap p = i.thenMap b) :
    ∃ r : Map C X, i.thenMap r = a ∧ r.thenMap p = b :=
  KanFibration.lift_monic (arbitrary h) m v a b e

theorem extend_labels (v : Room V) {D : Sub B} (a : Vertical.Anodyne D.asPart)
    (F : Family D.toSimp (labels V)) (h : Fills (fst F)) :
    ∃ G : Family B (labels V), Fills (fst G) ∧ pull G D.incl = F := by
  obtain ⟨u,e⟩ := Boxes.extend a (classifier_kan (all_labels v)) (name F h).onSub
  have l : D.incl.thenMap u = name F h := Map.ext fun x => e x.val x.property
  refine ⟨_,fills_pull (universal_fills _) u,?_⟩
  change pull (universal _) (D.incl.thenMap u) = _
  rw [l,compute]

end
end WeakUnits.Pasting.Horn.Classifier
