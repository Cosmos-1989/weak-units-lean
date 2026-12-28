module
public import WeakUnits.LabelledFibrancy
public import WeakUnits.FullCompletionDK

@[expose] public section

/-! # All simplices supported by a small family of objects lie in one full enriched nerve -/

namespace WeakUnits.Rezk.Kan.Enriched.Full
open Tamsamani Transfer
open Theta.Positive (Theory)
open Theta.Positive.Rect.Multi (diagrams)
open MG (Chain Labelled)
open Pasting (Simp Map SimpIso KanObject KanFibration TrivialFibration HEquiv)
open Classical
noncomputable section
variable {C : Theta.Cat} {M : Theta.Pre C → Prop} {m n k l : Nat}
  {I : Type} {U : I → (diagrams M).Obj}

theorem full (P : Theory M) (d : Function.Injective U) : Basis.FullModel (embed U) := by
  refine ⟨mono d,prepared P U,?_⟩
  intro m a p k t
  refine covered t.val fun i => ⟨(a i).point 0,?_⟩
  exact congrArg (fun x : Chain (atDegree M k) 0 => x.point 0) (t.property i).symm

def kernel (U : I → (diagrams M).Obj) : Setoid I where
  r a b := U a = U b
  iseqv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩

def thin (U : I → (diagrams M).Obj) : Quotient (kernel U) → (diagrams M).Obj :=
  Quotient.lift U (fun _ _ h => h)

theorem injective (U : I → (diagrams M).Obj) : Function.Injective (thin U) := by
  intro x y
  induction x using Quotient.inductionOn with | _ x =>
  induction y using Quotient.inductionOn with | _ y =>
  exact fun h => Quotient.sound h

theorem exhausted (P : Theory M) : Basis.Exhausted (strings M) := by
  intro d
  let J := Σ i, Fin ((d.shape i).1+1)
  let R : J → (diagrams M).Obj := fun z => (d.val z.1).point z.2
  refine ⟨nerve (thin R),embed (thin R),full P (injective R),?_⟩
  exact fun i => covered (d.val i) (fun j => ⟨Quotient.mk _ ⟨i,j⟩,rfl⟩)

theorem dk (P : Theory M) : MG.DK (CSS.unit (strings M)) := (exhausted P).dk

end
end WeakUnits.Rezk.Kan.Enriched.Full
