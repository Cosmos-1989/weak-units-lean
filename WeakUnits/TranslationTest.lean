module
public import WeakUnits.NativeQuasiCriterion

@[expose] public section

/-! # Weak units expressed only in terms of the realized binary span -/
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

open Pasting.Translation (Test test_iff flip)
open Rect.Prolong.Tables.MarkedTable (liftUnit)

/-- Each translation is witnessed by a family of triangles parametrized by
a space whose variable input and output are both equivalences. -/
structure WeakAt (w : Closed h (down U) a) (p : Cells.Hom (atoms N) x x) : Prop where
  idem : ClassOf (down U) _ (mul h p p) p
  left : ∀ (y : A.X a) (t : (theta n).Obj),
    Test (((table h w).fst x x y).val t) (((table h w).snd x x y).val t)
      (((table h w).out x x y).val t) (liftEntry U p t)
  right : ∀ (y : A.X a) (t : (theta n).Obj),
    Test (((table h w).snd y x x).val t) (((table h w).fst y x x).val t)
      (((table h w).out y x x).val t) (liftEntry U p t)

theorem test_weak (w : Closed h (down U) a) (k : ProductCompatible (down U))
    (p : Cells.Hom (atoms N) x x) : WeakAt (U := U) w p ↔ Weak h w k p := by
  have l (y : A.X a) (t) :=
    test_iff ((table h w).binary k x x y t) (((table h w).out x x y).val t) (liftEntry U p t)
  have r (y : A.X a) (t) :=
    test_iff (flip ((table h w).binary k y x x t)) (((table h w).out y x x).val t) (liftEntry U p t)
  exact ⟨fun q => ⟨(computes h w k p p).trans q.idem,fun y t => (l y t).mp (q.left y t),
    fun y t => (r y t).mp (q.right y t)⟩,fun q => ⟨(computes h w k p p).symm.trans q.idem,
    fun y t => (l y t).mpr (q.left y t),fun y t => (r y t).mpr (q.right y t)⟩⟩

/-- The two recursive requirements on a layer of the nerve. -/
structure Admits (U : FamilyOf (n := n+1) (extend h N)) : Prop where
  closed : ∀ a, Closed h (down U) a
  units : ∀ a (x : A.X a), ∃ v : Cells.Hom (atoms N) x x, WeakAt (U := U) (closed a) v

theorem Admits.layer (b : Admits U) (k : ProductCompatible (down U)) (m : UnitMarking U) :
    LayerTest U k := by
  refine ⟨b.closed,?_,m⟩
  intro a x
  obtain ⟨v,l⟩ := b.units a x
  exact ⟨v,(test_weak (U := U) _ k v).mp l⟩

theorem LayerTest.admits (b : LayerTest U k) : Admits U :=
  ⟨b.closed,fun a x => ⟨b.unit x,(test_weak (U := U) _ k _).mpr (b.units a x).choose_spec⟩⟩

theorem LayerTest.weak_at (b : LayerTest U k) (p : Cells.Hom (atoms N) x x) :
    WeakAt (U := U) (b.closed a) p ↔ IsIdentity U a x p :=
  (test_weak (U := U) _ k p).trans (b.recognized x p)

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
