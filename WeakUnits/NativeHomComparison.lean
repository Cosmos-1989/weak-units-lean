module
public import WeakUnits.NativeHomLabel

@[expose] public section

/-! # Comparison from the realization of a strict hom to the hom in the realization -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive Family
namespace Native

open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
namespace Labels
variable {A : Layer S} {N : System A.next (site n)}
    {h : d < directions} {T : Pre (theta (n+1))} {e : A.Ends}
    {R H : (theta n).Obj} {k : Nat}
    (p : Mor ((extend h N).space a) (restrict (site (n+1)) T))

variable (b : A.Ends)
    (D : Marking (globes (n+1)) ((extend h N).space b.wall))
    (q : Mor ((extend h N).space b.wall) (restrict (site (n+1)) T))
    {E : Marking (globes n) (N.space b)}

def below : Marking (globes n) (N.space b) where
  has i t := D.has (Fin.succ (n := n) i) (String.bead (N := N) (x := (globes n).upper i) t)

def Raises (E : Marking (globes n) (N.space b)) :=
  ∀ i v, E.has i v → (below b D).has i v

theorem valid (k : CompleteSegal T) (l : (D.valid T).has q.plain) (r : Raises b D E) :
    (E.valid (room b q)).has (inner b q).plain := by
  intro i v t
  have z := Outer.Transport.reflect (m := 0)
    (Outer.Action.forget (C := theta n) (X := T) (point q b.src) (point q b.tgt))
    k.family.next (Outer.Transport.full_pair _ _) i
  exact z _ (l _ _ (r i v t))

theorem realize_inner (k : CompleteSegal T) (l : (D.valid T).has q.plain) (r : Raises b D E) :
    ∃ p : Transform (realize E) (room b q), (insert E).seq (arrow (site n) p) = inner b q :=
  (Realization.adjoints E (complete _ _ k) _).mpr (valid b D q k l r)

def compare (r : Raises b D E) : Transform (realize E) (room b (insert D)) :=
  (realize_inner b D (insert D) (Realization.complete _) (marked D) r).choose

theorem agrees (r : Raises b D E) :
    (insert E).seq (arrow (site n) (compare b D r)) = inner b (insert D) :=
  (realize_inner b D (insert D) (Realization.complete _) (marked D) r).choose_spec

theorem criterion (r : Raises b D E) :
    Pointwise (compare b D r) ↔ Realization.Presents E (inner b (insert D))
      (valid b D (insert D) (Realization.complete _) (marked D) r) :=
  Realization.pointwise_iff E (complete b (insert D) (Realization.complete _)) _ (agrees b D r)

end Labels
end Native
end
end WeakUnits.Cells
