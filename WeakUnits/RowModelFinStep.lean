module
public import WeakUnits.RowModelBinary

@[expose] public section

/-! # Splitting off the first factor in a tuple of marked diagrams -/
namespace WeakUnits.Cells.Native
open Theta Theta.Site Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Disks (globes)
noncomputable section
variable {n : Nat} {P Q R : Space (site n)}
    {A : Marking (globes n) P} {F : Marking (globes n) Q} {G : Marking (globes n) R}
namespace ModelFor
open Assembly (prod productMarks pairMarks)
variable {m : Nat} {E : Fin (m+1) → Space (site n)} (D : ∀ i, Marking (globes n) (E i))
abbrev tailMark := productMarks (fun i : Fin m => D i.succ)

def split : Marking.Hom (productMarks D) (pairMarks (D 0) (tailMark D)) where
  map := {
    val := fun _ => ⟨fun u => (u 0,fun i => u i.succ),fun _ _ => rfl⟩
    natural := fun _ _ _ => rfl }
  keep _ _ e := ⟨e 0,fun i => e i.succ⟩

def join : Marking.Hom (pairMarks (D 0) (tailMark D)) (productMarks D) where
  map := {
    val := fun _ => ⟨fun u => Fin.cases u.1 u.2,by
      intro k l g w
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl⟩
    natural := by
      intro t u k g h x
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl }
  keep := by
    intro i u h j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact h.1
    · exact h.2 k

theorem join_split : (join D).seq (split D) = Marking.Hom.unit _ :=
  Marking.Hom.ext (Mor.ext fun _ _ _ => rfl)

theorem split_join : (split D).seq (join D) = Marking.Hom.unit _ := by
  apply Marking.Hom.ext
  apply Mor.ext
  intro t k u
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

end ModelFor
end
end WeakUnits.Cells.Native
