module
public import WeakUnits.BinaryLayers

@[expose] public section

/-! # Testing a strict action by a diagram with unique top cells -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
noncomputable section

open Theta.Positive Family
namespace Native.Labels
open Outer (CompleteSegal ob)
open Outer.Action (hom atPair)
open Disks (globes)
open Realization (insert realize send marked Pointwise)
open Outer.DK (sends onHomAt)
open Pasting (HEquiv)

variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {a : B} {b : C} {A : Layer S} {A' : Layer T} {N : System A.next (site n)}
    {N' : System A'.next (site n)} {h : d < 4}
    {D : FamilyOf (n := n+1) (extend h N)}
    {E : FamilyOf (n := n+1) (extend h N')}

namespace Binary

open Arrays (LayerTest)
open Arrays.PointModel (indiscrete one topMap)
open Rect.Prolong.Tables (ProductCompatible)
variable {f : FaceMap T S} {i : Fin 4} {z : B} {p : Step f A' A}
    {K : Layer A.next} {V : FamilyOf (n := 1) (extend h (Native.constant K (site 0)))}
    {k : ProductCompatible (down V)}

def Bij {X Y : Type} (f : X → Y) := Function.Injective f ∧ Function.Surjective f

theorem right_unit {X Y : Type} (g : X → Y) :
    Bij (fun v : X × Unit => g v.1) ↔ Bij g :=
  ⟨fun ⟨i,s⟩ => ⟨fun _ _ e => congrArg Prod.fst (i (a₁ := (_,())) (a₂ := (_,())) e),
    fun y => let ⟨t,e⟩ := s y; ⟨t.1,e⟩⟩,fun ⟨i,s⟩ =>
    ⟨fun _ _ e => Prod.ext (i e) rfl,fun y => let ⟨t,e⟩ := s y; ⟨(t,()),e⟩⟩⟩

theorem left_unit {X Y : Type} (g : X → Y) :
    Bij (fun v : Unit × X => g v.2) ↔ Bij g :=
  ⟨fun ⟨i,s⟩ => ⟨fun _ _ e => congrArg Prod.snd (i (a₁ := ((),_)) (a₂ := ((),_)) e),
    fun y => let ⟨t,e⟩ := s y; ⟨t.2,e⟩⟩,fun ⟨i,s⟩ =>
    ⟨fun _ _ e => Prod.ext rfl (i e),fun y => let ⟨t,e⟩ := s y; ⟨((),t),e⟩⟩⟩

def right1 (h : d < 4) (j : S.P i a (f.map b) z)
    (m : Step p.next (indiscrete A'.next) K) : Prop :=
  (∀ t, ∃ x y, Adjacent K ⟨d,h⟩ rfl (fun _ => Eq) z (A.op j x (p.val b y)) t) ∧
  ∀ (x x' : A.X a) (y y' : A'.X b), Bij (fun u : Cells.Hom K x x' =>
    K.op (low j x x' (p.val b y) (p.val b y')) u (m.val (bd y y') ()))

def left1 (h : d < 4) (j : S.P i (f.map b) a z)
    (m : Step p.next (indiscrete A'.next) K) : Prop :=
  (∀ t, ∃ y x, Adjacent K ⟨d,h⟩ rfl (fun _ => Eq) z (A.op j (p.val b y) x) t) ∧
  ∀ (y y' : A'.X b) (x x' : A.X a), Bij (fun u : Cells.Hom K x x' =>
    K.op (low j (p.val b y) (p.val b y') x x') (m.val (bd y y') ()) u)

end Binary

end Native.Labels
end
end WeakUnits.Cells
