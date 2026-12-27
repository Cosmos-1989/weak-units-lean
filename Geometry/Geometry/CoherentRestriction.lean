module
public import Geometry.IntervalExtension

@[expose] public section

/-! # The space of coherent extensions of invertible edges lifts against all monomorphisms -/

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

theorem section_of_rlp (h : (MorphismProperty.monomorphisms SSet.{u}).rlp p) :
    ∃ s : Y ⟶ X, s ≫ p = 𝟙 _ ∧ Inverses p s := by
  let _ : HasLiftingProperty (initial.to Y) p := h _ (show Mono (initial.to Y) by infer_instance)
  have sq : CommSq (initial.to X) (initial.to Y) p (𝟙 Y) := ⟨by subsingleton⟩
  exact ⟨sq.lift,sq.fac_right,trivial_inverses h _ sq.fac_right⟩

namespace Inv

def restrict (X : SSet.{u}) : diagrams interval X ⟶ obj X :=
  name (arrow ▷ _ ≫ (ihom.ev interval).app X) (arrow_good _)

theorem path_restrict (t : Y ⟶ diagrams interval X) :
    path (t ≫ restrict X) = arrow ▷ Y ≫ uncurry t := by
  rw [path_pre,restrict,path_name,uncurry_eq]
  rfl

theorem restriction_rlp (X : SSet.{u}) [X.Quasicategory] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (restrict X) := by
  intro Y Z i hi
  let _ : Mono i := hi
  constructor
  intro t f sq
  have e := congrArg path sq.w
  rw [path_restrict,path_pre] at e
  obtain ⟨T,l,r⟩ := coherent_lift i (uncurry t) (path f) e (good f)
  refine ⟨⟨curry T,by rw [← curry_natural_left,r,curry_uncurry],path_injective ?_⟩⟩
  rw [path_restrict,uncurry_curry,l]

theorem restrict_end (X : SSet.{u}) (j : Fin 2) :
    restrict X ≫ atEnd X j = atTime X j := by
  rw [atEnd_fac,restrict,path_name,← Category.assoc,arrow_end]
  rfl

theorem restriction_pair (X : SSet.{u}) [X.Quasicategory] :
    ∃ s, s ≫ restrict X = 𝟙 _ ∧ Pair (restrict X) s := by
  obtain ⟨s,e,d⟩ := section_of_rlp (restriction_rlp X)
  exact ⟨s,e,d,inferInstance,quasi⟩

theorem both (X : SSet.{u}) [X.Quasicategory] (j : Fin 2) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (atEnd X j) := by
  obtain ⟨s,e,-⟩ := section_of_rlp (restriction_rlp X)
  intro Y Z i hi
  let _ := endpoint_rlp X j i hi
  constructor
  intro f g sq
  have c : CommSq (f ≫ s) i (atTime X j) g :=
    ⟨by rw [← restrict_end,Category.assoc,← Category.assoc s,e,Category.id_comp,sq.w]⟩
  exact ⟨⟨c.lift ≫ restrict X,
    by rw [← Category.assoc,c.fac_left,Category.assoc,e,Category.comp_id],
    by rw [Category.assoc,restrict_end,c.fac_right]⟩⟩

end Inv

end
end WeakUnits.Geometry.Joyal
