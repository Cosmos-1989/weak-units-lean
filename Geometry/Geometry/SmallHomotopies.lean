module
public import Geometry.LargeHomotopies
public import Geometry.Cylinders

@[expose] public section

/-! # Simplicial homotopy equivalences of small Mathlib simplicial sets -/

namespace WeakUnits.Geometry
open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

namespace Small
open SSet MonoidalCategory
variable {K L M : SSet.{0}} {X Y Z : Pasting.Simp}

theorem representation (K : SSet.{0}) : diagram (fromSet K) = K := by
  refine Functor.hext (fun _ => rfl) ?_
  intro a b f
  apply heq_of_eq
  apply ConcreteCategory.hom_ext
  intro x
  change K.map (simplexHom (operator f.unop)).op x = K.map f x
  rw [simplexHom_operator,Quiver.Hom.op_unop]

theorem ranges (K : SSet.{0}) : ∃ X : Pasting.Simp, diagram X = K :=
  ⟨_,representation K⟩

theorem path {f g : Pasting.Map X Y} (h : Pasting.Homotopic f g) :
    Large.Path (arrow f) (arrow g) := by
  induction h with
  | step e => exact .rel _ _ ⟨homotopy e⟩
  | symm _ a => exact .symm _ _ a
  | trans _ _ a b => exact .trans _ _ _ a b

theorem homotopic {f g : K ⟶ L} (h : Large.Path f g) :
    Pasting.Homotopic (extract f) (extract g) := by
  obtain ⟨A,rfl⟩ := ranges K
  obtain ⟨B,rfl⟩ := ranges L
  induction h with
  | rel a b e =>
    obtain ⟨s,rfl⟩ := (homEquiv A B).surjective a
    obtain ⟨t,rfl⟩ := (homEquiv A B).surjective b
    exact .step (readHomotopy (f := s) (g := t) e.some)
  | refl _ => exact .refl _
  | symm _ _ _ a => exact a.symm
  | trans _ _ _ _ _ a b => exact a.trans b

theorem path_iff {f g : K ⟶ L} :
    Large.Path f g ↔ Pasting.Homotopic (extract f) (extract g) := by
  refine ⟨homotopic,?_⟩
  obtain ⟨A,rfl⟩ := ranges K
  obtain ⟨B,rfl⟩ := ranges L
  obtain ⟨a,rfl⟩ := (homEquiv A B).surjective f
  obtain ⟨b,rfl⟩ := (homEquiv A B).surjective g
  exact path (f := a) (g := b)

theorem equivalence {f : K ⟶ L} :
    Large.IsHomotopyEquivalence f ↔ Pasting.HEquiv (extract f) := by
  constructor
  · rintro ⟨g,l,r⟩
    exact ⟨extract g,(homotopic l).symm,(homotopic r).symm⟩
  obtain ⟨A,rfl⟩ := ranges K
  obtain ⟨B,rfl⟩ := ranges L
  rintro ⟨g,l,r⟩
  exact ⟨arrow g,path_iff.mpr l.symm,path_iff.mpr r.symm⟩

theorem on_arrow {f : Pasting.Map X Y} :
    Large.IsHomotopyEquivalence (arrow f) ↔ Pasting.HEquiv f := equivalence

end Small
end
end WeakUnits.Geometry
