module
public import Geometry.RestrictedEquivalence
public import Geometry.FullLinkedVertices

@[expose] public section

/-! # The essential image is invariant under equivalence of source and target -/

namespace WeakUnits.Geometry.Joyal.Image
open CategoryTheory Opposite SSet Limits
open scoped Simplicial
noncomputable section
universe u

open MonoidalCategory MonoidalClosed
open SimplicialHo (diagrams)
variable {X Y Z K L : SSet.{u}} {P : X _⦋0⦌ → Prop}

open SimplicialHo (Categorical Related Pair)
variable {V : SSet.{u}} {Q : Y _⦋0⦌ → Prop}

variable {f : X ⟶ Y} {g : Z ⟶ V} {r : X ⟶ Z} {s : Y ⟶ V}

theorem onto_of_categorical [X.Quasicategory] [Z.Quasicategory] (h : Categorical r) :
    Onto r := by
  obtain ⟨t,k⟩ := SimplicialHo.categorical_iff.mp h
  exact fun z => ⟨t.app _ z,(link k.counit z).symm⟩

theorem range_square [Y.Quasicategory] [V.Quasicategory]
    (a : Onto r) (b : Categorical s) (e : Related (r ≫ g) (f ≫ s)) (y : Y _⦋0⦌) :
    Range f y ↔ Range g (s.app _ y) := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨r.app _ x,(link e x).trans (h.map s)⟩
  rintro ⟨z,h⟩
  obtain ⟨x,w⟩ := a z
  exact ⟨x,(linked_iff b _ _).mp ((link e x).symm.trans ((w.map g).trans h))⟩

variable [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory] [V.Quasicategory]

theorem compare_images (a : Categorical r) (b : Categorical s)
    (e : Related (r ≫ g) (f ≫ s)) :
    ∃ t : Essential f ⟶ Essential g,
      Categorical t ∧ t ≫ incl g = incl f ≫ s ∧ Related (r ≫ into g) (into f ≫ t) := by
  have h := range_square (onto_of_categorical a) b e
  let t := restrictTo (P := Range f) (Q := Range g) s (fun x => (h x).mp)
  refine ⟨t,restricted_equivalence b h (range_closed g),rfl,?_⟩
  apply full_related
  exact e

theorem into_iff (a : Categorical r) (b : Categorical s)
    (e : Related (r ≫ g) (f ≫ s)) : Categorical (into f) ↔ Categorical (into g) := by
  obtain ⟨t,k,_,v⟩ := compare_images a b e
  have w := equivalent_categorical v
  exact ⟨fun p => Marked.cancel_left a (w.mpr (Marked.test_comp p k)),
    fun q => Marked.cancel_right k (w.mp (Marked.test_comp a q))⟩

end
end WeakUnits.Geometry.Joyal.Image
