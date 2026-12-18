module
public import WeakUnits.ChangeDescent
public import WeakUnits.CartesianVertices
public import WeakUnits.DwyerKan

@[expose] public section

/-! # Recognition of Segal targets by fixed vertices and essential surjectivity -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Unital
noncomputable section
open Entire (whole)
open Pasting (Sub)
variable {B : Collapses C}

open Ordinal (Vtx Surj atVertex)
variable {S A H D E R : Shape C}

namespace Change
open Outer (ob)
open Prism (Sweep Palette)
open Entire (Double)
variable {X Y T : Pre (wreath C)} {V W J : Simp} (q : Map V (ob X))

open Pasting (PartialMap SimpIso)
open Pasting.Arc (fibre)
open Pasting.Families (pi)
open Repetition (ground)
open Bar.Diagram.NatMap (kan_seq)
variable {f : Transform X Y} {B₀ : Support C}

open Outer.Action (hom)

def intervalIso (X : Pre (wreath C)) (x : C.Obj) (z : (corners X (susp x)).obj 0) :
    SimpIso (withTips X (susp x) z) ((hom X (z 0) (z 1)).obj x) where
  to := ⟨fun t => ⟨t.val,congrFun t.property 0,congrFun t.property 1⟩,fun _ _ => rfl⟩
  inv :=
    { app := fun t => ⟨t.val,funext fun i => by
        have r : i = 0 ∨ i = 1 := by
          exact (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        rcases r with rfl|rfl
        · exact t.property.1
        exact t.property.2⟩
      natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

theorem FixedEquiv.faithful (h : FixedEquiv f) : Outer.DK.FullyFaithful f := by
  intro a b x
  let z : (corners X (susp x)).obj 0 := fun i => if i.val = 0 then a else b
  exact ((HEquiv.of_iso (intervalIso X x z).symm).comp (h (susp x) z)).comp
    (HEquiv.of_iso (intervalIso Y x ((atTips f (susp x)).app z)))

theorem FixedEquiv.of_equiv (f : Transform X Y) (k : KanObject (ob X)) (l : KanObject (ob Y))
    (a : ∀ S, KanFibration (tips X S)) (b : ∀ S, KanFibration (tips Y S))
    (w : ∀ x, HEquiv (f.val x)) : FixedEquiv f :=
  fun S _ => Pasting.Over.equiv _ _ _ rfl (a S) (b S) (Pasting.Families.kan fun _ => k)
    (Pasting.Families.kan fun _ => l) (w _)
    (Pasting.Families.equiv (f := fun _ : Vtx S.len => f.val (pt C)) (fun _ => w _)
      (fun _ => k) (fun _ => l))

open Pasting.MappingPath (last fibration)
variable {X Y : Pre (theta (n+1))} {f : Transform X Y}

theorem fixed_spines (k : SegalFibrant (Support.thetaSystem (n+1)) X) (l : InjectiveFibrant Y)
    (h : FixedEquiv (C := theta n) f) (e : Outer.DK.Essential (C := theta n) f) :
    SegalFibrant (Support.thetaSystem (n+1)) Y := by
  let q := Outer.DK.points f
  let S := Support.thetaSystem n
  have a : KanObject (ob X) := object_kan k.injective _
  have b : KanObject (ob Y) := object_kan l _
  have d : KanFibration (last q) := fibration _ a b
  have t := covers q a b (fun x => Pasting.ComponentsOf.image_zero.mpr (e x))
  have r := Boundary.Core.segal (n := n+1) (Boundary.good k _) (Pasting.discrete_kan _)
    (injective (last q) l d) ((induced f).thenMap (insert q))
    (fun i => through_paths h a (tips_kan k.injective S i) l S)
  exact segal_of_cover (B₀ := S) (last q) l d t r

end Change

end
end Unital

end Positive
end WeakUnits.Theta
