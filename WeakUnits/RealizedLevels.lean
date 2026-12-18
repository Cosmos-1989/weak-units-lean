module
public import WeakUnits.LevelHoms
public import WeakUnits.TopCriterion

@[expose] public section

/-! # A complete model of the labelled globular levels of a strict four-category -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}

open Theta.Positive.Outer (CompleteSegal ob)
open Theta.Positive.Realization (Pointwise)
open Pasting (Simp SimpIso HEquiv)
namespace Model
noncomputable section

open Level
open Pasting (Map discrete)
variable {A B : Four.{0}}

structure Data (A : Four.{0}) where
  base : Level (objects A.O) 4
  one : Level A.one 3
  two : Level A.two 2
  three : Level A.three 1
  four : Level A.four 0
  to₁ : base.Fibres one
  to₂ : one.Fibres two
  to₃ : two.Fibres three
  to₄ : three.Fibres four
  cells : ∀ a, Map (discrete (A.four.X a)) ((four.target a).obj (theta 0).pt)

structure Valid (U : Data A) : Prop where
  coherent : Coherent A
  k₀ : U.base.Complete
  k₁ : U.one.Complete
  k₂ : U.two.Complete
  k₃ : U.three.Complete
  k₄ : U.four.Complete
  onto₀ : U.base.Onto
  onto₁ : U.one.Onto
  onto₂ : U.two.Onto
  onto₃ : U.three.Onto
  sees₀ : U.base.Detects (fun _ => StrictMap.rel0 A)
  sees₁ : U.one.Detects A.rel1
  sees₂ : U.two.Detects A.rel2
  sees₃ : U.three.Detects A.rel3
  sees₄ : ∀ a, HEquiv (U.cells a)
  value₄ : ∀ a x, (U.cells a).app x = U.four.label a x

structure MapOver (U : Data A) (V : Data B) (f : StrictMap A B) where
  base : Arrow U.base V.base (onObjects f.obj)
  one : Arrow U.one V.one f.one
  two : Arrow U.two V.two f.two
  three : Arrow U.three V.three f.three
  four : Arrow U.four V.four f.four
  holds₀ : Level.Preserves base
  holds₁ : Level.Preserves one
  holds₂ : Level.Preserves two
  holds₃ : Level.Preserves three
  square₁ : Commutes U.to₁ V.to₁ base one
  square₂ : Commutes U.to₂ V.to₂ one two
  square₃ : Commutes U.to₃ V.to₃ two three
  square₄ : Commutes U.to₄ V.to₄ three four
  cells : ∀ a x, let Y := (V.four.target (f.three.next.map a)).obj (theta 0).pt
                 Y.cls (((four a).val _).app (U.four.label a x)) = Y.cls (V.four.label _ (f.four.val a x))

end
end Model
end WeakUnits.Cells
