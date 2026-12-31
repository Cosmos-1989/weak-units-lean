module
public import Geometry.IndependentComparison
public import WeakUnits.MultiplicativeDiagrams

@[expose] public section

/-! # The quasicategorical and ordinary consequences of the small diagram test -/

namespace WeakUnits.Geometry.DiagramCriterion
open CategoryTheory MonoidalClosed Categories
open scoped Simplicial
open Ordinary (Relative RelFun DiagramInverses)
open SimplicialHo (diagrams Related Inverses)
open Joyal.Marked (Inverts inverting inclusion)
open WeakUnits.Geometry.Localization (original)
noncomputable section
variable {C D : Relative.{1,0}} {X Y : SSet.{1}}

/-- Weak arrows contain identities and are closed under composition. -/
structure Laws (A : Relative.{1,0}) : Prop where
  ids : ∀ x, A.weak (A.one x)
  comp : ∀ {x y z} {f : A.Hom x y} {g : A.Hom y z},
    A.weak f → A.weak g → A.weak (A.mul f g)

/-- The marked 1-simplices are exactly the weak arrows. -/
abbrev arrowsOf {A : Type 1} [Category.{0} A] (W : MorphismProperty A)
    (e : (CategoryTheory.nerve A) _⦋1⦌) : Prop := W e.hom

/-- In every quasicategory target, restriction is an equivalence onto the
full functor quasicategory spanned by the inverting diagrams. -/
structure Universal {A : Type 1} [Category.{0} A] (W : MorphismProperty A)
    (i : CategoryTheory.nerve A ⟶ X) : Prop where
  target : X.Quasicategory
  arrows : Inverts (arrowsOf W) i
  restriction : ∀ (T : SSet.{1}) [T.Quasicategory],
    ∃ (r : diagrams X T ⟶ inverting (arrowsOf W) T) (s : inverting (arrowsOf W) T ⟶ diagrams X T),
      r ≫ inclusion (arrowsOf W) T = (pre i).app T ∧ Inverses r s

/-- The map on the original nerves. -/
abbrev onNerve (F : RelFun C D) : original C ⟶ original D :=
  CategoryTheory.nerveMap (functor F.toFun)

/-- Strictly commuting squares for one choice of the two localizations. -/
def Realizes (F : RelFun C D) (G : RelFun D C) : Prop :=
  ∃ (K L : SSet.{1}) (i : original C ⟶ K) (j : original D ⟶ L) (p : K ⟶ L) (q : L ⟶ K),
    Universal (weak C) i ∧ Universal (weak D) j ∧ i ≫ p = onNerve F ≫ j ∧
      j ≫ q = onNerve G ≫ i ∧ Inverses p q

/-- Extend the prescribed functor, up to invertible transformation. -/
def Extends (F : RelFun C D) (i : original C ⟶ X) (j : original D ⟶ Y) (p : X ⟶ Y) :=
  Related (i ≫ p) (onNerve F ≫ j)

/-- With arbitrary localization maps, any two extensions of F and G
are mutually inverse. Both extensions exist. -/
def AnyModels (F : RelFun C D) (G : RelFun D C) : Prop :=
  ∀ {K L : SSet.{1}} {i : original C ⟶ K} {j : original D ⟶ L},
    Universal (weak C) i → Universal (weak D) j →
    (∃ p, Extends F i j p) ∧ (∃ q, Extends G j i q) ∧
      ∀ {p q}, Extends F i j p → Extends G j i q → Inverses p q

/-- The same pair induces a single equivalence of Mathlib's ordinary localizations. -/
def OrdinaryModels (F : RelFun C D) (G : RelFun D C) : Prop :=
  ∃ e : (weak C).Localization ≌ (weak D).Localization,
    Nonempty (functor F.toFun ⋙ (weak D).Q ≅ (weak C).Q ⋙ e.functor) ∧
    Nonempty (functor G.toFun ⋙ (weak C).Q ≅ (weak D).Q ⋙ e.inverse)

open Joyal.Marked (IsLocalization restrict restrict_inclusion)
open WeakUnits.Geometry.Localization (quasi quasiUnit inducedQuasi)

/-- The inverse functor test agrees with the criterion by mapping out to
all quasicategories. Both use the full subcomplex of inverting diagrams. -/
theorem universal_iff {A : Type 1} [Category.{0} A] {W : MorphismProperty A}
    {i : CategoryTheory.nerve A ⟶ X} :
    Universal W i ↔ IsLocalization (arrowsOf W) i := by
  constructor
  · intro h
    refine ⟨h.target,h.arrows,?_⟩
    intro T _
    obtain ⟨r,s,u,t⟩ := h.restriction T
    have v : restrict h.arrows T = r :=
      (cancel_mono (inclusion (arrowsOf W) T)).mp ((restrict_inclusion h.arrows T).trans u.symm)
    rw [v]
    exact t.categorical
  intro h
  let _ := h.target
  refine ⟨h.target,h.arrows,?_⟩
  intro T _
  let _ := Joyal.Marked.quasi (arrowsOf W) T
  obtain ⟨s,k⟩ := SimplicialHo.categorical_iff.mp (h.universal T)
  exact ⟨_,s,restrict_inclusion h.arrows T,k⟩

theorem Laws.multiply (c : Laws C) : (weak C).IsMultiplicative where
  id_mem x := c.ids x.val
  comp_mem _ _ a b := c.comp a b

/-- A zigzag on each small relative diagram on the source and a global
zigzag on the target suffice to compare the two localizations. -/
theorem from_diagrams {F : RelFun C D} {G : RelFun D C}
    (c : Laws C) (d : Laws D) (e : DiagramInverses F G) :
    Realizes F G ∧ AnyModels F G ∧ OrdinaryModels F G := by
  let _ := c.multiply
  let _ := d.multiply
  have k := e.localize_multiplicative c.comp d.comp c.ids d.ids
  have h := Localization.compared (Strings.both k)
  have a := h.localizedComparison
  refine ⟨⟨quasi C,quasi D,quasiUnit C,quasiUnit D,inducedQuasi F,inducedQuasi G,
    universal_iff.mpr a.source, universal_iff.mpr a.target,
    a.square,a.inverse_square,a.equivalence.toInverses⟩,?_,(Categories.from_localized k).together⟩
  intro K L i j u v
  have t := h.in_models (universal_iff.mp u) (universal_iff.mp v)
  exact ⟨t.forward.exists_map,t.backward.exists_map,
    fun hp hq => (t.compare hp hq).1.toInverses⟩

end
end WeakUnits.Geometry.DiagramCriterion
