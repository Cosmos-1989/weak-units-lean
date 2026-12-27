module
public import WeakUnits.NativeFlagIdentity

@[expose] public section

/-! # Transport of the strict compatibility tests to the vertices of the nerve -/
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

open Native.String (bead bead_mul as_bead)
open Disks (globes)

variable {L : Layer A.next} {K : System L.next (site n)} {j' : d+1 < directions}
    {F : FamilyOf (n := n+2) (extend h (extend j' K))} {R' : Parallel L}

theorem point_pairs (e : Related (n := n) (A := L) (down F) = R') :
    CompatibleUnits (atoms (n := n+1) (extend j' K)) ⟨d,h⟩ rfl (ClassOf (down F)) ↔
      CompatibleUnits L ⟨d,h⟩ rfl R' := by
  constructor
  · intro l i a b c p x y f g u v
    have r := l p x y _ _ ((point_acts (F := F) e f).mpr u) ((point_acts (F := F) e g).mpr v)
    apply (point_acts (F := F) e _).mp
    exact (congrArg (IsIdentity F c (A.op p x y))
      ((pointCover K j').mult (low p x x y y) f g).symm).mp r
  intro l i a b c p x y f g u v
  obtain ⟨r,rfl⟩ := (pointCover K j').onto (bd x x) f
  obtain ⟨s,rfl⟩ := (pointCover K j').onto (bd y y) g
  have k := l p x y r s ((point_acts (F := F) e r).mp u) ((point_acts (F := F) e s).mp v)
  have m := (point_acts (F := F) e _).mpr k
  exact ((pointCover K j').mult (low p x x y y) r s) ▸ m

theorem point_units (e : Related (n := n) (A := L) (down F) = R') (s : Correct F) :
    HasUnits L ⟨d,h⟩ rfl R' := by
  subst R'
  exact FaceMap.Cover.lift_units ⟨d,h⟩ rfl (reflCover A) (pointCover K j')
    (points (down F)) (identity_classes F s)

theorem last_units {F : FamilyOf (n := 1) (extend h (Native.constant L (site 0)))}
    (s : Correct F) : HasUnits L ⟨d,h⟩ rfl (fun _ => Eq) := by
  have k := identity_classes F s
  rw [ground_eq] at k
  exact k

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
