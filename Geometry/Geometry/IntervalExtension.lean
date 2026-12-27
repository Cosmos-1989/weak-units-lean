module
public import Geometry.CoherentTransport

@[expose] public section

/-! # Relative extension at either endpoint of the walking isomorphism -/

namespace WeakUnits.Geometry.Joyal
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u
variable {X Y Z W : SSet.{u}} {m n : ℕ} {p : X ⟶ Y} {i : Fin (n + 2)}

open MonoidalCategory MonoidalClosed
variable {P : X _⦋0⦌ → Prop}

open SimplicialHo

open SSet.HomotopyCategory (homMk)
open Joyal.Prism (atPoint endAt Good)

def exchange : interval.{u} ⟶ interval.{u} where
  app _ := ↾fun t => ⟨Fin.rev ∘ t.down⟩
  naturality _ _ _ := rfl

theorem exchange_involutive : exchange.{u} ≫ exchange = 𝟙 _ := by
  ext k x
  apply ULift.ext
  funext l
  exact Fin.rev_rev _

theorem exchange_end (Y : SSet.{u}) (j : Fin 2) :
    atBit Y j ≫ exchange ▷ Y = atBit Y j.rev := rfl

theorem interval_start [X.Quasicategory] (i : Y ⟶ Z) [Mono i]
    (t : interval ⊗ Y ⟶ X) (g : Z ⟶ X) (e : atBit Y 0 ≫ t = i ≫ g) :
    ∃ T : interval ⊗ Z ⟶ X, atBit Z 0 ≫ T = g ∧ interval ◁ i ≫ T = t := by
  obtain ⟨f,v,w,h⟩ := Inv.lift_family i _ g
    (by rw [← Category.assoc,arrow_end,e]) (arrow_good t)
  obtain ⟨T,l,r⟩ := coherent_lift i t f w.symm h
  exact ⟨T,by rw [← arrow_end,Category.assoc,l,v],r⟩

theorem interval_extension [X.Quasicategory] (i : Y ⟶ Z) [Mono i]
    (t : interval ⊗ Y ⟶ X) (g : Z ⟶ X) (j : Fin 2) (e : atBit Y j ≫ t = i ≫ g) :
    ∃ T : interval ⊗ Z ⟶ X, atBit Z j ≫ T = g ∧ interval ◁ i ≫ T = t := by
  fin_cases j
  · exact interval_start i t g e
  obtain ⟨T,l,r⟩ := interval_start i (exchange ▷ Y ≫ t) g e
  refine ⟨exchange ▷ Z ≫ T,l,?_⟩
  change exchange ▷ Y ≫ interval ◁ i ≫ T = _
  rw [r,← Category.assoc,← comp_whiskerRight,exchange_involutive,id_whiskerRight,
    Category.id_comp]

def atTime (X : SSet.{u}) (i : Fin 2) : diagrams interval X ⟶ X :=
  atBit _ i ≫ (ihom.ev _).app X

theorem atTime_fac (f : Y ⟶ diagrams interval X) (i : Fin 2) :
    f ≫ atTime X i = atBit Y i ≫ uncurry f := by
  rw [uncurry_eq]
  rfl

theorem endpoint_rlp (X : SSet.{u}) [X.Quasicategory] (j : Fin 2) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (atTime X j) := by
  intro Y Z i hi
  let _ : Mono i := hi
  constructor
  intro f g sq
  obtain ⟨T,l,r⟩ := interval_extension i (uncurry f) g j ((atTime_fac f j).symm.trans sq.w)
  exact ⟨⟨curry T,by rw [← curry_natural_left,r,curry_uncurry],
    by rw [atTime_fac,uncurry_curry,l]⟩⟩

def constPath (X : SSet.{u}) : X ⟶ diagrams interval X :=
  curry (forgetBit X)

theorem constPath_end (X : SSet.{u}) (j : Fin 2) :
    constPath X ≫ atTime X j = 𝟙 _ := by
  rw [atTime_fac,constPath,uncurry_curry]
  rfl

theorem endpoint_equivalence (X : SSet.{u}) [X.Quasicategory] (j : Fin 2) :
    Pair (atTime X j) (constPath X) :=
  ⟨trivial_inverses (endpoint_rlp X j) _ (constPath_end X j),inferInstance,inferInstance⟩

end
end WeakUnits.Geometry.Joyal
