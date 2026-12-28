module
public import WeakUnits.ProductMarkings

@[expose] public section

/-! # An isomorphism on marked positive nerves before realization -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B C D : Type} {d n w : Nat}
    {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}

open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal ob)
open Outer.Action (hom)
open Rect.Multi (Top)
open Labels (point inner room)
open Labels.Joint (individual)
open Recognition (Covers)
open Pasting (HEquiv)
open Assembly (binary_complete)

variable {U : Tower w S n} {V : Tower w T n}
    (f : FaceMap R S) (g : FaceMap R T)
open Coord

open Disks (globes)
open Assembly (pairMarks)

open Realization (send Pointwise)
variable (r : U.Recursive) (s : V.Recursive) (a : D)

theorem injective (t : (theta n).Obj) : Function.Injective (project f g U V t a) := by
  intro x y e
  rw [← merge_project f g U V t a x,e,merge_project]

def unpair :
    Mor ((U.nerve (f.map a)).prod (V.nerve (g.map a))) ((product f g U V).obj.nerve a) where
  val t := ⟨fun x => merge f g U V t a x.1 x.2,fun _ _ => rfl⟩
  natural := by
    intro t z m j h x
    let P := product f g U V
    let M := (P.fst.onNerve.mor a).pair (P.snd.onNerve.mor a)
    apply injective f g a t
    refine (project_merge f g U V _ a _ _).trans ?_
    have k := M.natural j h (n := m) (merge f g U V z a x.1 x.2)
    exact (k.trans (congrArg (((U.nerve _).prod (V.nerve _)).act j h).app
      (project_merge f g U V z a x.1 x.2))).symm

def nerveMerge :
    Marking.Hom (pairMarks (U.marks (f.map a)) (V.marks (g.map a))) ((product f g U V).obj.marks a) :=
  ⟨unpair f g a,fun j t e => merge_marked f g r s a j t.1 t.2 e.1 e.2⟩

theorem project_inverse :
    (nervePair f g r s a).seq (nerveMerge f g r s a) = Marking.Hom.unit _ :=
  Marking.Hom.ext (Mor.ext fun z _ v => merge_project f g U V z a v)

theorem inverse_project :
    (nerveMerge f g r s a).seq (nervePair f g r s a) = Marking.Hom.unit _ :=
  Marking.Hom.ext (Mor.ext fun z _ v => project_merge f g U V z a v.1 v.2)

theorem nerve_equiv : Pointwise (send (nervePair f g r s a)) := by
  apply Realization.sends_cover _ (covers_marks f g r s a)
  intro t
  exact HEquiv.of_iso
    ⟨(nervePair f g r s a).map.val t,(nerveMerge f g r s a).map.val t,
      fun x => merge_project f g U V t a x,
      fun y => project_merge f g U V t a y.1 y.2⟩

end
end WeakUnits.Cells.Native.Tower.Tensor
