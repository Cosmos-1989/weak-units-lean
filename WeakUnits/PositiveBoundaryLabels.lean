module
public import WeakUnits.PositiveHomEquivalences
public import WeakUnits.TowerRecognition

@[expose] public section

/-! # Iterating the labelling of hom objects in a positive target -/
namespace WeakUnits.Cells.Native.Recognition.PositiveFamily
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open GlobeTest (Obj space Good transfer)
open Disks (globes)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {a : B}

variable {N : System A.next (site n)}
    {E F : B → Space (site (n+1))}
    (q : ∀ a, Mor ((extend h N).space a) (E a))
    (p : ∀ a, Mor ((extend h N).space a) (F a))

def mark (x : A.X a) : Obj (E a) := ((q a).val _).app (m := 0) (String.point N x)

def target (b : A.Ends) : Space (site n) := space (E b.wall) (mark q b.src) (mark q b.tgt)

def onHom (b : A.Ends) : Mor (N.space b) (target q b) where
  val x :=
    { app t := ⟨((q b.wall).val (susp x)).app (String.bead (N := N) t),
        ((q b.wall).natural (Strings.source x) (vertex_mem (site n) _ _) (String.bead (N := N) t)).symm.trans
          ((congrArg (((q b.wall).val _).app) (String.source h t)).trans
            (((q b.wall).val _).natural (Pasting.Arrow.drop _) (String.point N b.src))),
        ((q b.wall).natural (Strings.target x) (vertex_mem (site n) _ _) (String.bead (N := N) t)).symm.trans
          ((congrArg (((q b.wall).val _).app) (String.target h t)).trans
            (((q b.wall).val _).natural (Pasting.Arrow.drop _) (String.point N b.tgt)))⟩
      natural u t := Subtype.ext (((q b.wall).val _).natural u (String.bead (N := N) t)) }
  natural f k t := Subtype.ext ((congrArg (((q b.wall).val (susp _)).app)
    (String.up h t f k).symm).trans
      ((q b.wall).natural (up f) (up_mem k) (String.bead (N := N) t)))

theorem good (k : ∀ a, Good (E a)) (b : A.Ends) : Good (target q b) := (k _).hom _ _

variable (g : ∀ a, Mor (E a) (F a)) (e : ∀ a, (q a).seq (g a) = p a)

include e in
theorem objects (x : A.X a) : GlobeTest.send (g a) (mark q x) = mark p x :=
  congrArg (fun j : Mor ((extend h N).space a) (F a) =>
    (j.val (theta (n+1)).pt).app (m := 0) (String.point N x)) (e a)

def change (e : ∀ a, (q a).seq (g a) = p a) (b : A.Ends) : Mor (target q b) (target p b) :=
  transfer (g b.wall) (objects q p g e b.src) (objects q p g e b.tgt)

theorem changed (b : A.Ends) : (onHom q b).seq (change q p g e b) = onHom p b :=
  Mor.ext fun t m v => Subtype.ext (congrArg (fun j : Mor ((extend h N).space b.wall) (F b.wall) =>
    (j.val (susp t)).app (m := m) (String.bead (N := N) (b := b) (x := t) v)) (e b.wall))

theorem equivalent (k : ∀ a, Good (E a)) (l : ∀ a, Good (F a))
    (w : ∀ a, (g a).Weak) (b : A.Ends) : (change q p g e b).Weak :=
  GlobeTest.transfer_weak _ _ _ (k _) (l _) (w _)

end
end WeakUnits.Cells.Native.Recognition.PositiveFamily
