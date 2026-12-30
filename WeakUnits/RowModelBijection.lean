module
public import WeakUnits.RowModelMaps

@[expose] public section

/-! # Recovering all arrows between represented nerves, compatibly with composition -/
namespace WeakUnits.Cells.Native
open Theta Theta.Site Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Disks (globes)
noncomputable section
variable {n : Nat} {P Q R : Space (site n)}
    {A : Marking (globes n) P} {F : Marking (globes n) Q} {G : Marking (globes n) R}
namespace ModelFor
variable (X : ModelFor A) (Y : ModelFor F) (Z : ModelFor G)

def read (p : Arrow X.obj Y.obj) : Marking.Hom A F :=
  X.decode.seq ((Decoding.marked p).seq Y.encode)

theorem read_map (u : Marking.Hom A F) : read X Y (map X Y u) = u := by
  unfold read
  rw [map_square]
  exact congrArg (fun t : Marking.Hom A A => t.seq u) X.right

theorem map_read (p : Arrow X.obj Y.obj) : map X Y (read X Y p) = p := by
  apply marked_inj
  rw [lift_eq]
  let u := Decoding.marked p
  have e := congrArg (fun t : Marking.Hom (Decoding.weakUnits X.obj) (Decoding.weakUnits X.obj) =>
    t.seq (u.seq (Y.encode.seq Y.decode))) X.left
  exact e.trans (congrArg (fun t => u.seq t) Y.left)

theorem read_comp (p : Arrow X.obj Y.obj) (q : Arrow Y.obj Z.obj) :
    read X Z (p.seq q) = (read X Y p).seq (read Y Z q) := by
  have e := map_comp X Y Z (read X Y p) (read Y Z q)
  rw [map_read,map_read] at e
  exact (congrArg (read X Z) e).trans (read_map X Z _)

theorem read_inj {p q : Arrow X.obj Y.obj} (e : read X Y p = read X Y q) : p = q :=
  (map_read X Y p).symm.trans ((congrArg (map X Y) e).trans (map_read X Y q))

end ModelFor
end
end WeakUnits.Cells.Native
