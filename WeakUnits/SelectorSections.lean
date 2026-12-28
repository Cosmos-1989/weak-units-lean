module
public import WeakUnits.SelectorGround

@[expose] public section

/-! # Eliminating the singleton in the domains of strict translations -/
namespace WeakUnits.Cells.Native.Labels
open Theta Theta.Site Theta.Positive
open Disks (globes)
open Realization (insert realize send Pointwise)
open Pasting (HEquiv discrete_iff)
open Theta.Positive.Selector
variable {B C : Type} {d k w v : Nat} {S : Signature B d w} {T : Signature C k v}

noncomputable section
namespace SelectorZero

open Assembly (pairMarks)
variable {F : System S (site 0)} {G : System T (site 0)}
    (D : FamilyOf F) (E : FamilyOf G) (a : B) (b : C)

def prefixOne : Marking.Hom (D a) (pairMarks J (D a)) :=
  ⟨⟨fun _ => ⟨fun y => ((),y),fun _ _ => rfl⟩,fun _ _ _ => rfl⟩,fun j => Fin.elim0 j⟩

def suffixOne : Marking.Hom (D a) (pairMarks (D a) J) :=
  ⟨⟨fun _ => ⟨fun y => (y,()),fun _ _ => rfl⟩,fun _ _ _ => rfl⟩,fun j => Fin.elim0 j⟩

theorem section_equiv {n : Nat} {P Q : Space (site n)}
    {L : Marking (globes n) P} {M : Marking (globes n) Q}
    (s : Marking.Hom L M) (p : Marking.Hom M L)
    (c : s.seq p = Marking.Hom.unit L) (h : Pointwise (send p)) : Pointwise (send s) := by
  have e := Realization.send_comp s p
  rw [c,Realization.send_unit] at e
  intro t
  exact HEquiv.cancel_right (h t) ((congrArg (fun g => HEquiv (Transform.val g t)) e).mp
    ⟨Pasting.identity _,.refl _,.refl _⟩)

theorem along {n : Nat} {P Q R : Space (site n)}
    {L : Marking (globes n) P} {M : Marking (globes n) Q} {N : Marking (globes n) R}
    (s : Marking.Hom L M) (f : Marking.Hom M N)
    (h : Pointwise (send s)) : Pointwise (send f) ↔ Pointwise (send (s.seq f)) := by
  rw [Realization.send_comp]
  exact ⟨fun a t => (h t).comp (a t),fun b t => HEquiv.cancel_left (h t) (b t)⟩

theorem left_criterion (f : Marking.Hom (pairMarks J (D a)) (E b)) :
    Pointwise (send f) ↔
      Function.Injective (fun v : value F a => (f.map.val (theta 0).pt).app (m := 0) ((),v)) ∧
      Function.Surjective (fun v : value F a => (f.map.val (theta 0).pt).app (m := 0) ((),v)) := by
  have w := point.drop_left (((insert J).val (theta 0).pt).app (m := 0) ())
    (pair markedOne D PUnit.unit a)
  exact (along (prefixOne D a) f (section_equiv _ _ rfl w)).trans
    (criterion D E a b ((prefixOne D a).seq f))

theorem right_criterion (f : Marking.Hom (pairMarks (D a) J) (E b)) :
    Pointwise (send f) ↔
      Function.Injective (fun v : value F a => (f.map.val (theta 0).pt).app (m := 0) (v,())) ∧
      Function.Surjective (fun v : value F a => (f.map.val (theta 0).pt).app (m := 0) (v,())) := by
  have w := point.drop_right (((insert J).val (theta 0).pt).app (m := 0) ())
    (pair D markedOne a PUnit.unit)
  exact (along (suffixOne D a) f (section_equiv _ _ rfl w)).trans
    (criterion D E a b ((suffixOne D a).seq f))

end SelectorZero
end
end WeakUnits.Cells.Native.Labels
