module
public import WeakUnits.ConnectedPureNerve

@[expose] public section

/-! # Recovering the actual generators of the free layer from the cells of weight one -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d : Nat} {S : Signature B d} {T : Signature C d}
    {i j : Fin 4} {a b c : B} {A : Layer S}
noncomputable section

open Theta.Positive Theta.Positive.Rect Theta.Collapse
namespace Native

namespace Letters
variable {G : B → Type}

def token {a} : Term S G a → Option (G a)
  | .gen g => some g
  | .mul _ _ _ => none

theorem invariant {x y : Term S G a} (h : Eqn x y) : token x = token y := by
  induction h with
  | sym _ ih => exact ih.symm
  | seq _ _ ih jh => exact ih.trans jh
  | _ => rfl

def read (x : (free S G).X a) : Option (G a) :=
  Quotient.lift token (fun _ _ h => invariant h) x

theorem injective (S : Signature B d) (G : B → Type) :
    Function.Injective (fun x : Sigma G =>
      (⟨x.1,includeGen S x.2⟩ : Sigma (free S G).X)) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ e
  obtain rfl : a = b := congrArg Sigma.fst e
  have k : includeGen S (G := G) x = includeGen S y := eq_of_heq (Sigma.mk.inj e).2
  obtain rfl : x = y := Option.some.inj (congrArg read k)
  rfl

end Letters

abbrev CellsAt (N : System S (site n)) := Sigma (headLayer N).X

/-- A free upper layer together with its lower-dimensional nerve data. -/
structure Alphabet (N : System S (site n)) (E : Type) where
  arity : Arity (headLayer N)
  measured : Measured N arity
  nontrivial : Nontrivial N arity
  decomposes : Decomposes N arity
  descent : Descends N
  name : E → CellsAt N
  distinct : Function.Injective name
  detect : ∀ x : CellsAt N, arity.count x.2 = 1 ↔ ∃ i, name i = x

namespace Alphabet

def base (S : Signature B d) (G : B → Type) :
    Alphabet (constant (free S G) (site 0)) (Sigma G) where
  arity := Arity.freeArity S G
  measured := constant_measured _ _
  nontrivial := constant_nontrivial _ _
  decomposes := free_decomposes _ _
  descent := free_descends _ _
  name i := ⟨_,includeGen S i.2⟩
  distinct := Letters.injective S G
  detect := by
    rintro ⟨a,x⟩
    constructor
    · intro h
      obtain ⟨y,rfl⟩ := (Arity.one (S := S) (G := G) (a := a) x).mp h
      exact ⟨⟨a,y⟩,rfl⟩
    · rintro ⟨⟨b,y⟩,e⟩
      cases e
      rfl

end Alphabet

end Native
end
end WeakUnits.Cells
