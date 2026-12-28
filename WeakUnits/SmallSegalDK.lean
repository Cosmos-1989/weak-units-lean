module
public import WeakUnits.SmallReflectorTransfer

@[expose] public section

/-! # The Dwyer–Kan theorem for small Segal spaces inside the large completion -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer
open Classical
noncomputable section
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
  {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {f : Hom X Y}

variable {A D : Space.{0} 1} {T Z : Space.{1} 1}
open TupleFrame (enlarge leave)

theorem faithful {f : Hom T Z} (h : ∀ {m} (a : Tuple T m), Invertible (fibreNat f a)) :
    MG.FullyFaithful f := by
  refine ⟨?_,h⟩
  intro x y
  suffices ∀ (q : Tuple Z 1) (e : (fun i => f.app (MG.endsOf x y i)) = q)
      (v : Hom (MG.fixedHom T x y) (fibre Z q)),
      (∀ {p k} (t : (MG.fixedHom T x y).pt p k), (v.app t).val = f.app t.val) → Invertible v from
    this _ (MG.sent_ends f x y) (MG.onArrows f x y) (fun _ => rfl)
  rintro _ rfl v w
  have e : v = fibreNat f (MG.endsOf x y) := Hom.ext fun t => Subtype.ext (w t)
  rw [e]
  exact h _

theorem Reflects.dk {i : Hom A T} (h : Reflects i) (d : Line.Segal A) :
    MG.DK ((leave A).comp i) := by
  refine ⟨faithful ?_,?_⟩
  · intro m z
    have l : Invertible (fibreNat (leave A) z) :=
      ⟨fibreNat (TupleFrame.enter A) (fun j => (z j).down),.refl _,.refl _⟩
    exact l.comp (h.fixed d (fun j => (z j).down))
  intro y
  obtain ⟨x,rfl⟩ := h.essential d y
  induction x using Quotient.inductionOn with
  | _ x => exact ⟨cls (enlarge A) (p := zero 1) ⟨x⟩,rfl⟩

theorem completion_reflects (A : Space.{0} 1) :
    Reflects ((TupleFrame.enter A).comp (CSS.unit (enlarge A))) :=
  ⟨CSS.complete _,fun {_} d =>
    (CSS.universal _ d).invertible.comp ((up_invertible A).before _).zero⟩

theorem small_dk (d : Line.Segal A) : MG.DK (CSS.unit (enlarge A)) :=
  (completion_reflects A).dk d

end
end WeakUnits.Rezk.Kan.Basis
