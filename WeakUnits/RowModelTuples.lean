module
public import WeakUnits.RowModelFinStep
public import WeakUnits.RowModelTerminal

@[expose] public section

/-! # Finite products of strict models with the specified marked nerve, including the empty product -/
namespace WeakUnits.Cells.Native
open Theta Theta.Site Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Disks (globes)
noncomputable section
variable {n : Nat} {P Q R : Space (site n)}
    {A : Marking (globes n) P} {F : Marking (globes n) Q} {G : Marking (globes n) R}
namespace ModelFor
open Assembly (prod productMarks)

section
variable {E : Fin 0 → Space (site n)} (D : ∀ i, Marking (globes n) (E i))

def forget : Marking.Hom (Decoding.weakUnits (J.singleton n)) (productMarks D) where
  map := {
    val := fun _ => ⟨fun _ i => Fin.elim0 i,fun _ _ => funext fun i => Fin.elim0 i⟩
    natural := fun _ _ _ => funext fun i => Fin.elim0 i }
  keep _ _ _ i := Fin.elim0 i

def name (t : (theta n).Obj) : ((J.singleton n).val.system.atShape t).X PUnit.unit :=
  Classical.choice (terminal_values (initial n) (J.fits n) PUnit.unit t).1

def select : Marking.Hom (productMarks D) (Decoding.weakUnits (J.singleton n)) where
  map := {
    val := fun t => ⟨fun _ => name t,fun _ _ => rfl⟩
    natural := fun _ _ _ => (terminal_values (initial n) (J.fits n) PUnit.unit _).2.elim _ _ }
  keep i _ _ := terminal_marks (initial n) (J.fits n) PUnit.unit i _

def empty : ModelFor (productMarks D) where
  obj := J.singleton n
  encode := forget D
  decode := select D
  left := Marking.Hom.ext (Mor.ext fun t _ _ =>
    (terminal_values (initial n) (J.fits n) PUnit.unit t).2.elim _ _)
  right := Marking.Hom.ext (Mor.ext fun _ _ _ => funext fun i => Fin.elim0 i)

end

def tuple : ∀ {m : Nat} {E : Fin m → Space (site n)}
    (D : ∀ i, Marking (globes n) (E i)), (∀ i, ModelFor (D i)) → ModelFor (productMarks D)
  | 0, _, D, _ => empty D
  | m+1, _, D, F =>
    (pair (F 0) (tuple (fun i : Fin m => D i.succ) (fun i => F i.succ))).change
      (join D) (split D) (join_split D) (split_join D)

end ModelFor
end
end WeakUnits.Cells.Native
