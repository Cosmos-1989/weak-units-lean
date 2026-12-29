module
public import Geometry.PlainPrismSpace
public import Geometry.DiagramPrismFilling
public import Geometry.Realization

@[expose] public section

/-! # The geometric realization of the extension space with prescribed track -/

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

open Diagrams.Families (requested Prisms decodePrism Fills fills_of_iso)
variable (h : Concrete.NoExtra A) (k : Concrete.NoExtra B)
    (v : Below A B) (e : Fin 2 → (Site.space B R).obj 0) (g : (Site.space A R).obj 1)

theorem fixed_track (n : ℕ) :
    display h R _ (requested (K := diagram (Site.space A R)) g n) =
      paramMap (𝟙 (domain A)) (CartesianMonoidalCategory.fst Δ[1] Δ[n]) ≫ tracks h R g :=
  rfl

def asPrism (n : ℕ) :
    Prisms (arrow (select R v)) e g n ≃
      Prism (includePart v) (fun j => vertices k R (e j)) (tracks h R g) n := by
  refine Equiv.subtypeEquiv (display k R (Δ[1] ⊗ Δ[n])) ?_
  intro u
  apply and_congr
  · apply forall_congr'
    intro j
    rw [← (display k R Δ[n]).injective.eq_iff,change,constant]
  rw [← (display h R (Δ[1] ⊗ Δ[n])).injective.eq_iff,along h k,fixed_track]

def prismIso : diagram (Theta.Indexed.Extensions (select R v) e g) ≅
    solutions (includePart v) (fun j => vertices k R (e j)) (tracks h R g) :=
  NatIso.ofComponents (fun a =>
    ((decodePrism (select R v) e g a.unop.len).trans (asPrism h k v e g a.unop.len)).toIso) (by
      intro a b d
      apply ConcreteCategory.hom_ext
      intro p
      apply Subtype.ext
      apply NatTrans.ext
      funext x
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro y
      rfl)

def solutionHomeo : Geometry.space (Theta.Indexed.Extensions (select R v) e g) ≃ₜ
    toTop.obj (solutions (includePart v) (fun j => vertices k R (e j)) (tracks h R g)) :=
  TopCat.homeoOfIso (toTop.mapIso (prismIso h k v e g))

end Prescribed
end
end WeakUnits.Geometry.Sites
