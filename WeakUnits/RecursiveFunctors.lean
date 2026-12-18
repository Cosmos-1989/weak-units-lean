module
public import WeakUnits.RecursiveIdentities

@[expose] public section

/-! # Strict functors, weak units and the Dwyer–Kan criterion -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {f : FaceMap S T} {i j : Fin 4} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

namespace FourNerve
variable {U V L : Four.{0}} (u : StrictMap U V) (v : StrictMap V L)

open Labels (FamilyOf down Correct Related)
open Labels.Arrays (LayerTest)
open Rect.Prolong.Tables (ProductCompatible)

open Native.String (point bead readBead peel)
open Labels.Arrays (UnitMarking IsIdentity Closed)
open Labels (atoms ClassOf)
open Disks (globes)

open Labels.Arrays (Admits WeakAt point_marks point_acts)

namespace Recursive
variable (r : Recursive U) (s : Recursive V)

/-- Preservation of every weak unit, with no chosen representatives. -/
structure PreservesUnits (u : StrictMap U V) : Prop where
  one : ∀ a (x : (objects U.O).X a) (v : Cells.Hom U.one x x),
    r.unit₁ v → s.unit₁ (x := u.obj x) (u.one.val _ v)
  two : ∀ a (x : (U.one).X a) (v : Cells.Hom U.two x x),
    r.unit₂ v → s.unit₂ (x := u.one.val a x) (u.two.val _ v)
  three : ∀ a (x : (U.two).X a) (v : Cells.Hom U.three x x),
    r.unit₃ v → s.unit₃ (x := u.two.val a x) (u.three.val _ v)
  four : ∀ a (x : (U.three).X a) (v : Cells.Hom U.four x x),
    r.unit₄ v → s.unit₄ (x := u.three.val a x) (u.four.val _ v)

theorem maps_iff (u : StrictMap U V) : PreservesUnits r s u ↔ StrictMap.Unital u := by
  constructor
  · intro h
    exact ⟨fun a x v e => (s.unit₁_iff _).mp (h.one a x v ((r.unit₁_iff v).mpr e)),
      fun a x v e => (s.unit₂_iff _).mp (h.two a x v ((r.unit₂_iff v).mpr e)),
      fun a x v e => (s.unit₃_iff _).mp (h.three a x v ((r.unit₃_iff v).mpr e)),
      fun a x v e => (s.unit₄_iff _).mp (h.four a x v ((r.unit₄_iff v).mpr e))⟩
  intro h
  exact ⟨fun a x v e => (s.unit₁_iff _).mpr (h.one a x v ((r.unit₁_iff v).mp e)),
    fun a x v e => (s.unit₂_iff _).mpr (h.two a x v ((r.unit₂_iff v).mp e)),
    fun a x v e => (s.unit₃_iff _).mpr (h.three a x v ((r.unit₃_iff v).mp e)),
    fun a x v e => (s.unit₄_iff _).mpr (h.four a x v ((r.unit₄_iff v).mp e))⟩

variable {u}
def DK (e : StrictMap.Unital u) :=
  (∀ y, ∃ x, StrictMap.rel0 V (u.obj x) y) ∧ Labels.EquivAll (keeps₁ e)

include r s

theorem dk (e : StrictMap.Unital u) : Realization.Pointwise (action e) ↔ DK e := by
  rw [criterion_all e,criterion₀ e r.comparisons s.comparisons]
  exact ⟨fun h => ⟨h.1 PUnit.unit,h.2⟩,fun h => ⟨fun _ => h.1,h.2⟩⟩

theorem weak_iff (e : StrictMap.Unital u) : StrictMap.Weak u ↔ DK e :=
  (r.criterion e s).symm.trans (r.dk s e)

end Recursive

end FourNerve
end Native
end
end WeakUnits.Cells
