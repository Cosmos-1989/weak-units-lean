module
public import WeakUnits.NativeTranslationsReverse

@[expose] public section

/-! # Weak units and the comparison test for one layer -/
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

theorem layer_of_correct (k : ProductCompatible (down U))
    (c : Correct U) (w : ∀ a, Closed h (down U) a) (r : UnitMarking U) :
    LayerTest U k := by
  refine ⟨w,?_,r⟩
  intro a x
  obtain ⟨p,l⟩ := identity_classes U c a x
  exact ⟨p,weak_of_acts (w a) c p l k⟩

theorem layer_iff (k : ProductCompatible (down U)) :
    LayerTest U k ↔ Correct U ∧ (∀ a, Closed h (down U) a) ∧ UnitMarking U :=
  ⟨fun L => ⟨L.correct,L.closed,L.marks⟩,fun v => layer_of_correct k v.1 v.2.1 v.2.2⟩

/-- When a comparison is known, the mapping-space test for weak units is
equivalent to the identity laws on the set of classes. -/
theorem weak_iff_identity (k : ProductCompatible (down U))
    (c : Correct U) (w : Closed h (down U) a) (p : Cells.Hom (atoms N) x x) :
    Weak h w k p ↔ IsIdentity U a x p :=
  ⟨acts h w k,fun s => weak_of_acts w c p s k⟩

end Arrays

end Labels
end Native
end
end WeakUnits.Cells
