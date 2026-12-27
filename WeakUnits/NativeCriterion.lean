module
public import WeakUnits.NativeHomNaturality
public import WeakUnits.DenseSquare
public import WeakUnits.LocalEquivalence

@[expose] public section

/-! # The recursive Dwyer–Kan test reduced to preservation of the canonical homs -/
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

def Related (D : FamilyOf (n := n+1) (extend h N)) (a : B) (x y : A.X a) :=
  (ob (C := theta n) (realize (D a))).cls (atObj D x) =
    (ob (C := theta n) (realize (D a))).cls (atObj D y)

theorem step_criterion (c : Correct D) (c' : Correct D') (a : B) :
    Pointwise (send (arrowAt e a)) ↔
      (∀ y, ∃ x, Related D' (f.map a) (p.val a x) y) ∧
        ∀ x y : A.X a, Pointwise (send (arrowAt (next e) (bd x y))) := by
  have v := Outer.DK.dense_square (send (arrowAt e a))
    (α := fun x : A.X a => atObj D x) (β := fun y : A'.X (f.map a) => atObj D' y)
    (u := p.val a) (point_natural e) (Realization.complete _) (Realization.complete _)
    (dense (D a)) (dense (D' _))
  exact v.trans ⟨fun ⟨g,r⟩ => ⟨g,fun x y => (hom_criterion e c c' x y).mp (r x y)⟩,
    fun ⟨g,r⟩ => ⟨g,fun x y => (hom_criterion e c c' x y).mpr (r x y)⟩⟩

def EquivAll {N : System S (site n)} {L : System T (site n)} {m : Map f N L}
    {D : FamilyOf N} {E : FamilyOf L} (e : Preserves m D E) :=
  ∀ a, Pointwise (send (arrowAt e a))

theorem layer_criterion (c : Correct D) (c' : Correct D') :
    EquivAll e ↔ p.OntoMod (Related D') ∧ EquivAll (next e) := by
  constructor
  · intro g
    refine ⟨fun a => ((step_criterion e c c' a).mp (g a)).1,?_⟩
    rintro ⟨a,x,y⟩
    exact ((step_criterion e c c' a).mp (g a)).2 x y
  rintro ⟨g,r⟩ a
  exact (step_criterion e c c' a).mpr ⟨g a,fun x y => r (bd x y)⟩

end Labels
end Native
end
end WeakUnits.Cells
