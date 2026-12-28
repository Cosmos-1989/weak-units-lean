module
public import WeakUnits.ProductBeads

@[expose] public section

/-! # The marking of the nerve product is exactly the pair of markings -/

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

theorem merge_marked (r : U.Recursive) (s : V.Recursive) (a : D) (j : Fin n)
    (x : (U.system.atShape ((globes n).upper j)).X (f.map a))
    (y : (V.system.atShape ((globes n).upper j)).X (g.map a))
    (k : (U.marks _).has j x) (l : (V.marks _).has j y) :
    ((product f g U V).obj.marks a).has j (merge f g U V _ a x y) := by
  induction U generalizing C D with
  | last => exact Fin.elim0 j
  | @step B d n S h A U ih =>
    cases V with
    | step _ L V =>
      let p := (first f g A L).next
      let q := (second f g A L).next
      induction j using Fin.cases with
      | zero =>
        obtain ⟨i,u,k',rfl⟩ := (unit_marks h U (f.map a) x).mp k
        obtain ⟨m,v,l',rfl⟩ := (unit_marks h V (g.map a) y).mp l
        let z : (pair f g A L).X a := (i,m)
        erw [merge_bead (U := U) (V := V) (h := h) z z u v]
        apply (marked_bead (U := (product p q U V).obj) _).mpr
        obtain ⟨u,rfl⟩ : ∃ b : Cells.Hom U.layer i i, name U b = u := ⟨_,name_read u⟩
        obtain ⟨v,rfl⟩ : ∃ b : Cells.Hom V.layer m m, name V b = v := ⟨_,name_read v⟩
        erw [merge_name p q U V (bd z z) u v]
        exact (acts_iff h (recursive p q r.tail s.tail) _).mpr
          (combine_acts r.tail s.tail z ((acts_iff h r.tail _).mp k') ((acts_iff h s.tail _).mp l'))
      | succ j =>
        obtain ⟨i,i',u,rfl⟩ := String.as_bead (N := U.system) (x := (globes n).upper j) x
        obtain ⟨m,m',v,rfl⟩ := String.as_bead (N := V.system) (x := (globes n).upper j) y
        let z : (pair f g A L).X a := (i,m)
        let z' : (pair f g A L).X a := (i',m')
        erw [merge_bead (U := U) (V := V) (h := h) z z' u v]
        exact ih p q r.tail s.tail (bd z z') j u v k l

def nervePair (r : U.Recursive) (s : V.Recursive) (a : D) :
    Marking.Hom ((product f g U V).obj.marks a) (pairMarks (U.marks (f.map a)) (V.marks (g.map a))) :=
  ⟨((product f g U V).fst.onNerve.mor a).pair ((product f g U V).snd.onNerve.mor a),
    fun j t e => ⟨first_marked f g r s a j t e,second_marked f g r s a j t e⟩⟩

theorem covers_marks (r : U.Recursive) (s : V.Recursive) (a : D) : (nervePair f g r s a).Covers := by
  rintro i ⟨x,y⟩ ⟨k,l⟩
  exact ⟨_,merge_marked f g r s a i x y k l,project_merge f g U V _ a x y⟩

end
end WeakUnits.Cells.Native.Tower.Tensor
