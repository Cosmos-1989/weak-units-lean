module
public import WeakUnits.NaturalChoiceComponents

@[expose] public section

/-! # Natural multiplications with a comparison to the strict composition map -/
namespace WeakUnits.Cells.Native.Tower.Tensor.Coherent
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Pasting (HEquiv Homotopic)
open Coord
noncomputable section
variable {B : Type} {d n w : Nat} {S : Signature B d w} {A : Layer S} {a : B}
    {U : Tower w A.next n} {h : d < w} {x : A.X a}
variable (D : Binary h U a)

variable (i j k : A.X a)
open RealizedProduct (underlying choices)

/-- The simplicial space of natural multiplications equipped with
a path comparing their composites to the strict map. -/
abbrev Choices :=
  choices (((D.fst i j k).action ()).pair ((D.snd i j k).action ())) ((D.out i j k).action ())

theorem acyclic : Pasting.Fillers.Acyclic (Choices D i j k) :=
  RealizedProduct.acyclic _ (D.comparison i j k) (Realization.complete _).fibrant.injective

theorem realizes :
    ∃ z : (Choices D i j k).obj 0, underlying z = multiply D i j k :=
  RealizedProduct.witness _ _ (Realization.complete _).fibrant.injective _ (strict_map D i j k)

theorem agrees (z : (Choices D i j k).obj 0) :
    let M := (H U i j).prod (H U j k)
    (M.maps (H U i k)).cls (underlying z).plain =
      (M.maps (H U i k)).cls (multiply D i j k).plain :=
  RealizedProduct.comparison _ _ (D.comparison i j k) (Realization.complete _).fibrant.injective
    (RealizedProduct.realizes _ _ z) (strict_map D i j k)

theorem restricts (z : (Choices D i j k).obj 0) {T : Pre (theta n)}
    (b : Transform T ((H U i j).prod (H U j k))) :
    (T.maps (H U i k)).cls (b.thenMap (underlying z)).plain =
      (T.maps (H U i k)).cls (b.thenMap (multiply D i j k)).plain :=
  congrArg (b.into (H U i k)).components (agrees D i j k z)

end
end WeakUnits.Cells.Native.Tower.Tensor.Coherent
