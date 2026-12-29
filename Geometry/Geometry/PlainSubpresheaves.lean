module
public import Geometry.PlainHomotopyExtension
public import Geometry.MathlibSubdomains

@[expose] public section

/-! # Subobjects after deleting the formal point and the resulting order isomorphism -/

namespace WeakUnits.Geometry.Sites
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site Theta.Positive
namespace Prescribed
open SSet MonoidalCategory Joyal.Prism
open Diagrams.Families (tensorValue)
open Diagrams.Families renaming tensorMap → paramMap
open Theta.Indexed.Parameters
variable {C : Theta.Cat} {W : Wide C}
    {K L : SSet.{0}} {U V : Pasting.Simp}

variable {X : SetPre (Augmented.cat W)} {A B : Part X} {R : Pre (Augmented.cat W)}
open Inert (domain includePart)

def underlying (X : SetPre (Augmented.cat W)) : (Pos W)ᵒᵖ ⥤ Type where
  obj x := X.obj (some x.unop)
  map f := TypeCat.ofHom (X.res (x := some _) (y := some _) f.unop)
  map_id _ := by ext t; exact X.ident t
  map_comp f g := by ext t; exact (X.comp (x := some _) (y := some _) (z := some _) g.unop f.unop t).symm

def sub (a : Part X) : Subfunctor (underlying X) where
  obj y := {t | a.has (x := some y.unop) t}
  map f _ h := a.stable (x := some _) (y := some _) f.unop h

def subobjects (r : X.obj none → False) : Part X ≃ Subfunctor (underlying X) where
  toFun := sub
  invFun a := {
    has := fun {x} => match x with
      | none => fun _ => False
      | some x => fun t => t ∈ a.obj (op (show Pos W from x))
    stable := by
      rintro (_|x) (_|y) f t k
      · exact (r t).elim
      · cases f
      · exact (r t).elim
      exact a.map (Quiver.Hom.op (show (show Pos W from x) ⟶ (show Pos W from y) from f)) k }
  left_inv := by
    intro a
    apply Site.Part.ext
    rintro (_|x) t
    · exact (r t).elim
    rfl
  right_inv _ := rfl

theorem sub_le (r : X.obj none → False) : sub A ≤ sub B ↔ Below A B := by
  constructor
  · intro i
    rintro (_|x) t h
    · exact (r t).elim
    exact i (op (show Pos W from x)) h
  exact fun i _ _ h => i _ h

def orders (r : X.obj none → False) :
    Subfunctor (underlying X) ≃o Subfunctor (FullComparison.asFunctor X) where
  toEquiv := (subobjects r).symm.trans (FullComparison.subdomains X)
  map_rel_iff' := by
    intro a b
    obtain ⟨u,rfl⟩ := (subobjects r).surjective a
    obtain ⟨v,rfl⟩ := (subobjects r).surjective b
    change FullComparison.subdomains X ((subobjects r).symm _) ≤
      FullComparison.subdomains X ((subobjects r).symm _) ↔ _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,FullComparison.sub_le]
    exact (sub_le r).symm

end Prescribed
end
end WeakUnits.Geometry.Sites
