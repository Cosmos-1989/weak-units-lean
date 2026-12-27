module
public import WeakUnits.NativeMarkReading

@[expose] public section

/-! # Recovering the marks from the classes of the inner realization -/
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
    {R H : (theta n).Obj}

namespace Arrays
open Rect (block uniform)
open Rect.Prolong
open Rect.Prolong.Tables (Names Face sub MarkedTable links flags)
open Unital.Ordinal (atVertex)
open Unital.Extension.Pin (unitStep)
open Row (ord)
variable {g l m : Nat} {r s t : (theta n).Obj}
  {x y z : A.X a}

open Rect.Prolong.Tables (ProductCompatible)
open Assembly (stable)
variable {U : FamilyOf (n := n+1) (extend h N)} {k : ProductCompatible (down U)}

open Native.String (bead)
variable {L : Layer A.next} {K : System L.next (site n)} {j' : d+1 < directions}
    {F : FamilyOf (n := n+2) (extend h (extend j' K))} {R' : Parallel L}

theorem point_acts (e : Related (n := n) (A := L) (down F) = R') (v : Cells.Hom L x x) :
    IsIdentity F a x (String.point K v) ↔ Acts L ⟨d,h⟩ rfl R' v := by
  subst R'
  exact (FaceMap.Cover.acts ⟨d,h⟩ rfl (reflCover A) (pointCover K j')
    (points (down F)) x v).symm

theorem point_marks (e : Related (n := n) (A := L) (down F) = R')
    (l : ∀ a (t : String (extend j' K) a (susp (theta (n+1)).pt)),
      (F a).has (0 : Fin (n+2)) t ↔
        ∃ x : A.X a, ∃ v : Cells.Hom L x x, Acts L ⟨d,h⟩ rfl R' v ∧
          bead (N := extend j' K) (x := (theta (n+1)).pt) (String.point K v) = t) :
    UnitMarking F := by
  intro a t
  refine (l a t).trans ?_
  constructor
  · rintro ⟨x,v,q,rfl⟩
    exact ⟨x,String.point K v,(point_acts (F := F) e v).mpr q,rfl⟩
  rintro ⟨x,v,q,rfl⟩
  let u : Cells.Hom L x x := v.node 0 (Nat.le_refl _)
  have h : String.point K u = v := String.point_empty v
  exact ⟨x,u,(point_acts (F := F) e u).mp (h.symm ▸ q),congrArg _ h⟩

theorem top_marks {F : FamilyOf (n := 1) (extend h (Native.constant L (site 0)))}
    (l : ∀ a (t : String (Native.constant L (site 0)) a (susp (theta 0).pt)),
      (F a).has (0 : Fin 1) t ↔
        ∃ x : A.X a, ∃ v : Cells.Hom L x x, Acts L ⟨d,h⟩ rfl (fun _ => Eq) v ∧
          bead (N := Native.constant L (site 0)) (x := (theta 0).pt) v = t) :
    UnitMarking F := by
  intro a t
  unfold IsIdentity
  rw [ground_eq]
  exact l a t

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
