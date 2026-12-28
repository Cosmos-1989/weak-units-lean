module
public import WeakUnits.PreparedCompletion
public import WeakUnits.SupportedCompletion

@[expose] public section

/-! # Full faithfulness of reflections with a discrete enriched source -/
namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer
open Classical
noncomputable section
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
  {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {f : Hom X Y}

variable {A D : Space.{0} 1} {T Z : Space.{1} 1}
open TupleFrame (enlarge leave)


theorem Reflects.prepared_fixed {i : Hom A T} (h : Reflects i) (d : Line.Prepared (Line.present A)) (a : Tuple A m) :
    Invertible (fibreNat i a) := by
  obtain ⟨g,e⟩ := (Line.Prepared.universal A).extend h.complete i
  have c := (Line.Prepared.universal A).reflects (Line.Prepared.complete A)
  have v : Invertible ((leave (Line.read (Line.Prepared.target (Line.present A)))).comp g) := c.compare h e
  rw [← e]
  exact ((d.fixed a).comp (enter_tuple _)).comp
    (TupleFrame.invertible_tuple c.complete.fibrant h.complete.fibrant v _)

theorem Reflects.prepared_essential {i : Hom A T} (h : Reflects i) (d : Line.Prepared (Line.present A)) :
    Function.Surjective (pcMap i (zero 1)) := by
  obtain ⟨g,e⟩ := (Line.Prepared.universal A).extend h.complete i
  have c := (Line.Prepared.universal A).reflects (Line.Prepared.complete A)
  have v : Invertible ((leave (Line.read (Line.Prepared.target (Line.present A)))).comp g) := c.compare h e
  have t : Invertible g := (up_invertible _).comp v
  intro y
  obtain ⟨b,rfl⟩ := (t.classes (zero 1)).2 y
  obtain ⟨a,rfl⟩ := d.essential b
  rw [← e]
  refine ⟨a,?_⟩
  induction a using Quotient.inductionOn with | _ x => rfl

end
end WeakUnits.Rezk.Kan.Basis
