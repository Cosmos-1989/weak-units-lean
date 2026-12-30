module
public import WeakUnits.PositiveEqualArrows

@[expose] public section

/-! # Bivariant computation of localized hom sets on positive sites -/
namespace WeakUnits.Theta.Positive.Derived
open Site
open Ordinary (Relative)
open Pasting (HEquiv KanTest)
noncomputable section
variable {C : Cat} {W : Wide C} {P Q R : Space W}
/-- No smallness assumption is made on the quotient of words.
The isomorphism with a small set of components is a conclusion. -/
def send (P : Space W) (h : Fibrant R) :
    (P.maps R).components → (all W).loc.Hom P R :=
  Quotient.lift (fun v => (all W).embed.map (Mor.forget v)) (by
    intro x y e
    apply same_arrow h
    rw [Mor.plain_forget,Mor.plain_forget]
    exact Quotient.sound e)

theorem send_map (h : Fibrant R) (f : Mor P R) :
    send P h ((P.maps R).cls f.plain) = (all W).embed.map f := rfl

theorem injective (P : Space W) (h : Fibrant R) : Function.Injective (send P h) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b p
  have e := equal_classes h (f := Mor.forget a) (g := Mor.forget b) p
  rwa [Mor.plain_forget,Mor.plain_forget] at e

theorem surjective (P : Space W) (h : Fibrant R) : Function.Surjective (send P h) := by
  intro a
  obtain ⟨f,rfl⟩ := represents h a
  exact ⟨_,send_map h f⟩

theorem natural_pre (h : Fibrant R) (f : Mor P Q) (x : (Q.maps R).components) :
    send P h ((f.into R).components x) = (all W).loc.mul ((all W).embed.map f) (send Q h x) :=
  Quotient.inductionOn x fun s => (all W).embed.mul f (Mor.forget s)

theorem natural_post (h : Fibrant R) (k : Fibrant Q) (g : Mor Q R) (x : (P.maps Q).components) :
    send P h ((g.out P).components x) = (all W).loc.mul (send P k x) ((all W).embed.map g) :=
  Quotient.inductionOn x fun s => (all W).embed.mul (Mor.forget s) g

end
end WeakUnits.Theta.Positive.Derived
