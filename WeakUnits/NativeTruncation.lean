module
public import WeakUnits.NativeRecognition

@[expose] public section

/-! # Descent of the component tests from point diagrams to globular cells -/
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
    {h : d < directions} {A' : Layer T} {N' : System A'.next (site n)}
    {p : Step f A A'} {m : Map p.next N N'} {x y : A.X a}
open Outer.DK (sends onHom onHomAt)

variable {D : FamilyOf (n := n+1) (extend h N)} {D' : FamilyOf (n := n+1) (extend h N')}
    (e : Preserves (n := n+1) (String.extendMap m h) D D')

open Outer.Action (vertex_src vertex_dst rel_iff)
open Outer (arr ob dom cod Same)
open Family.Mark (positive_leg)
variable {z : A.X a}

open Slice
variable (D)

def reflCover (A : Layer S) : (FaceMap.ident S).Cover A where
  src := A
  val _ := id
  mult _ _ _ := rfl
  onto _ v := ⟨v,rfl⟩

variable {L : Layer A.next} {K : System L.next (site n)} {j' : d+1 < directions}

def pointCover (K : System L.next (site n)) (j' : d+1 < directions) :
    (reflCover A).next.Cover (atoms (n := n+1) (extend j' K)) where
  src := L
  val _ := String.point K
  mult _ _ _ := String.ext (fun _ _ => rfl) fun i => Fin.elim0 i
  onto _ r := ⟨_,String.point_empty r⟩

theorem points (F : FamilyOf (n := n+1) (extend j' K)) :
    (pointCover K j').Detects (Related F) (ClassOf F) := fun _ _ _ => Iff.rfl

theorem adjacent_next (F : FamilyOf (n := n+2) (extend h (extend j' K))) (c : Correct F) :
    Related F = Adjacent L ⟨d,h⟩ rfl (Related (n := n) (A := L) (down F)) := by
  rw [adjacent F c]
  funext a x y
  exact propext (FaceMap.Cover.descend ⟨d,h⟩ rfl (reflCover A)
    (pointCover K j') (points (down F)) a x y).symm

theorem ground_eq {M : System S (site 0)} (F : FamilyOf M) :
    ClassOf F = fun _ => Eq := by
  funext a x y
  apply propext
  refine ⟨fun l => ?_,by rintro rfl; rfl⟩
  have w := (ground_equivalence F a (theta 0).pt).one (x := x) (y := y) l
  exact (Pasting.identity (Pasting.discrete (value M a))).connected (Quotient.exact w)

theorem adjacent_last (F : FamilyOf (n := 1) (extend h (Native.constant L (site 0)))) (c : Correct F) :
    Related F = Adjacent L ⟨d,h⟩ rfl (fun _ => Eq) := by
  rw [adjacent F c,ground_eq]
  rfl

end Labels
end Native
end
end WeakUnits.Cells
