module
public import Geometry.CorepresentedCells
public import WeakUnits.InternalVertices

@[expose] public section

/-! # Testing the category colimit with prescribed internal cells -/
namespace WeakUnits.Geometry.Unital
open CategoryTheory Limits Categories Opposite
open Theta Theta.Site StrictTower Sites.CollapseQuotient
noncomputable section
variable {V : StrictTower.Cartesian} {n : ℕ}

namespace Disks
open StrictTower.Globes
variable {A B : StrictCat n} {k : ℕ} {I : Type}

/-- The multispan diagram can be specified by cells of the old skeleton. -/
def attachment (b : I → Bool → (sections n k).obj A) :
    MultispanIndex (Adjoining.span I) (StrictCat n) where
  left _ := disk n k
  right j := match j with
    | none => A
    | some _ => disk n (k+1)
  fst i := inclusion n k i.2
  snd i := (evaluated A).symm (b i.1 i.2)

variable (b : I → Bool → (sections n k).obj A) (f : A ⟶ B)
    (t : I → (sections n (k+1)).obj B)

def assignments : ∀ j, (attachment b).right j ⟶ B
  | none => f
  | some i => (evaluated B).symm (t i)

def attached (w : ∀ i e, (bound n k e).app B (t i) = (sections n k).map f (b i e)) :
    Multicofork (attachment b) := by
  refine Multicofork.ofπ _ B (assignments b f t) ?_
  intro i
  apply (evaluated (k := k) B).injective
  exact (side_read n k i.2 ((globular n (k+1)).name (t i.1))).trans
    ((congrArg (StrictTower.Globes.side n k i.2 B.val) ((globular n (k+1)).read_name _)).trans
      ((w i.1 i.2).trans (((globular n k).post ((globular n k).name (b i.1 i.2)) f).trans
        (congrArg ((cells n k).map f) ((globular n k).read_name _))).symm))

theorem extension :
    Generated (n := n) (A := A.val) (B := B.val) k f t b ↔
      (∀ i e, (bound n k e).app B (t i) = (sections n k).map f (b i e)) ∧
      ∀ (D : StrictCat n) (p : A ⟶ D) (s : I → (sections n (k+1)).obj D),
        (∀ i e, (bound n k e).app D (s i) = (sections n k).map p (b i e)) →
        ∃! q : B ⟶ D, f ≫ q = p ∧ ∀ i, (sections n (k+1)).map q (t i) = s i := by
  constructor
  · intro w
    refine ⟨w.sides,fun D p s r => ?_⟩
    obtain ⟨q,e,v,h⟩ := w.universal (T := D.val) p s r
    exact ⟨q,⟨e,v⟩,fun u m => h u m.1 m.2⟩
  rintro ⟨e,g⟩
  refine ⟨e,fun {D} p s w => ?_⟩
  obtain ⟨q,⟨r,u⟩,v⟩ := g ⟨D⟩ p s w
  exact ⟨q,r,u,fun m h t' => v m ⟨h,t'⟩⟩

end Disks
end
end WeakUnits.Geometry.Unital
