module
public import WeakUnits.CompletedSupports
public import WeakUnits.SmallSegalDK

@[expose] public section

/-! # Descent of full faithfulness along small full subspaces -/
namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer
open Classical
noncomputable section
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
  {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {f : Hom X Y}

variable {A D : Space.{0} 1} {T Z : Space.{1} 1}
open TupleFrame (enlarge leave)


open Line (Prepared present tipsIn tipsOut line)
open Theta.Positive.Unital.Change (tips)

namespace Exhausted
variable (h : Exhausted T)
include h

theorem source (z : Tuple T m) : Fibrant (fibre T z) := by
  obtain ⟨A,j,d,l⟩ := h (Stage.points z)
  obtain ⟨a,rfl⟩ := Stage.read_points l
  exact d.fibrant a

theorem cover (z : Tuple T m) : Descent.Covered (fibreNat (CSS.unit T) z) := by
  intro w
  obtain ⟨s,e⟩ := Stage.support_family (Stage.forgetPins (a := z) w)
  let l : Bool → Family T := fun i => if i then s else Stage.points z
  obtain ⟨A,j,d,r⟩ := h (Family.join l)
  have u : (Stage.points z).In (range j) := Family.part r false
  have t : s.In (range j) := Family.part r true
  obtain ⟨a,rfl⟩ := Stage.read_points u
  obtain ⟨v,k,q⟩ := d.transfer a
  exact ⟨_,_,v,(Stage.mono (range j)).tuple (fun i => (Stage.seed j).app (a i)),k,q,
    Stage.supported (j := j) (a := a) (d := w) (e _ t)⟩

theorem fixed (z : Tuple T m) : Invertible (fibreNat (CSS.unit T) z) :=
  Descent.Covered.invertible (h.cover z) (h.source z)
    (TupleFrame.fibrant_tuple (CSS.complete T).fibrant _)

theorem faithful : MG.FullyFaithful (CSS.unit T) := Basis.faithful (fun z => h.fixed z)

end Exhausted
end
end WeakUnits.Rezk.Kan.Basis
