module
public import WeakUnits.ThetaLineFixed
public import WeakUnits.CompleteFullFaithful

@[expose] public section

/-! # Homotopy uniqueness of large reflections with fixed small input -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer
open Classical
noncomputable section
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
  {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {f : Hom X Y}

variable {A D : Space.{0} 1} {T Z : Space.{1} 1}
open TupleFrame (enlarge leave)

structure Reflects (i : Hom A T) : Prop where
  complete : CSS.Complete T
  universal : ∀ {Z : Space.{1} 1}, CSS.Complete Z → Invertible (Kan.restrict i Z)

theorem Universal.extend {i : Hom A D} (h : Universal i) (d : CSS.Complete Z) (f : Hom A Z) :
    ∃ g : Hom D Z, i.comp g = f := by
  obtain ⟨s,e⟩ := section_of_lifts (h.large d).lifts
  have a : ((name f).comp s).comp (Kan.restrict i Z) = name f :=
    Hom.ext fun x => e ((name f).app x)
  exact ⟨value ((name f).comp s),congrArg value a⟩

theorem Universal.reflects {i : Hom A D} (h : Universal i) (d : Complete D) :
    Reflects (i.comp (TupleFrame.enter D)) :=
  ⟨d.up,fun {_} k => ((up_invertible D).before _).zero.comp (h.large k).invertible⟩

theorem Reflects.compare {i : Hom A T} {j : Hom A Z} (h : Reflects i) (k : Reflects j)
    {g : Hom T Z} (e : i.comp g = j) : Invertible g := by
  apply Localization.Equivalence.invertible _ h.complete k.complete
  intro B b
  apply (h.universal b).cancel_right
  change Invertible (Kan.restrict (i.comp g) B)
  rw [e]
  exact k.universal b

theorem enter_tuple (a : Tuple A m) : Invertible (fibreNat (TupleFrame.enter A) a) :=
  ⟨fibreNat (leave _) (fun i => (TupleFrame.enter A).app (a i)),.refl _,.refl _⟩

theorem Reflects.fixed {i : Hom A T} (h : Reflects i) (d : Line.Segal A) (a : Tuple A m) :
    Invertible (fibreNat i a) := by
  obtain ⟨g,e⟩ := (Line.universal A).extend h.complete i
  have c := (Line.universal A).reflects (Line.complete A)
  have v : Invertible ((leave (Line.reflector A)).comp g) := c.compare h e
  rw [← e]
  exact ((Line.fixed d a).comp (enter_tuple _)).comp
    (TupleFrame.invertible_tuple c.complete.fibrant h.complete.fibrant v _)

theorem Reflects.essential {i : Hom A T} (h : Reflects i) (d : Line.Segal A) :
    Function.Surjective (pcMap i (zero 1)) := by
  obtain ⟨g,e⟩ := (Line.universal A).extend h.complete i
  have c := (Line.universal A).reflects (Line.complete A)
  have v : Invertible ((leave (Line.reflector A)).comp g) := c.compare h e
  have t : Invertible g := (up_invertible _).comp v
  intro y
  obtain ⟨b,rfl⟩ := (t.classes (zero 1)).2 y
  obtain ⟨a,rfl⟩ := Line.essential d b
  rw [← e]
  refine ⟨a,?_⟩
  induction a using Quotient.inductionOn with | _ x => rfl

end
end WeakUnits.Rezk.Kan.Basis
