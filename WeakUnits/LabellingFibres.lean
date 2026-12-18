module
public import WeakUnits.FullReflection
public import WeakUnits.GridStep

@[expose] public section

/-! # A relative diagram displaying the target of every labelling -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
namespace Family
noncomputable section

open Pasting (Map Simp)
open Pasting.Degeneracy (Full)
open Outer (CompleteFamily CompleteSegal)
open Disks (globes)
variable {F : Family S n} {G : Grids F} {X : Pre (theta n)}
    {T : B → Pre (theta n)} {Z : Simp} {R : Boundary (restrict (site n) X) Z}
    {v : Values G X} {p : ∀ a, Mor (G.diagrams a) (restrict (site n) (T a))}

structure Display (R : Boundary (restrict (site n) X) Z) (v : Values G X)
    (p : ∀ a, Mor (G.diagrams a) (restrict (site n) (T a))) where
  proj : ∀ a, Transform (T a) X
  full : ∀ a x, Full ((proj a).val x) (R.proj x)
  agree : ∀ a x (t : ((G.diagrams a).obj x).obj 0),
    ((proj a).val x).app (((p a).val x).app t) = v.val t.val t.property

namespace Display
variable (ds : Display R v p)

theorem agreement (a : B) (x : (theta n).Obj) {r : Nat}
    (t : ((G.diagrams a).obj x).obj r) :
    ((ds.proj a).val x).app (((p a).val x).app t) = ((v.map a).val x).app t := by
  let u := Pasting.Arrow.drop r
  exact (congrArg ((ds.proj a).val x).app (((p a).val x).natural u t)).trans
    ((((ds.proj a).val x).natural u _).trans
      (congrArg ((X.obj x).act u) (ds.agree a x t)))

include ds in
theorem valid (c : CompleteFamily R) (D : ∀ a, Marking (globes n) (G.diagrams a))
    (k : ∀ a (j : Fin n) t, (D a).has j t → Boundary.Marked X j (v.val t.val t.property)) :
    ∀ a, ((D a).valid (T a)).has (p a).plain := by
  intro a j t u
  exact Outer.Transport.reflect (ds.proj a) c (ds.full a) j _
    ((congrArg (Boundary.Marked X j) (ds.agree a _ t)).mpr (k _ _ _ u))

end Display

end
end Family
end WeakUnits.Cells
