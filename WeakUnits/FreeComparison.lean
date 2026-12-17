module
public import WeakUnits.Coreflection
public import WeakUnits.CoherentMaps
public import WeakUnits.Functorial

@[expose] public section
noncomputable section

/-!
# Relative comparison for the free resolutions of coherent four-dimensional structures

Objects carry identity classes and the compatibility conditions of
`Coherent`. Arrows are strict maps preserving the identity actions.
We use the recursive fibre tests of `StrictMap.Weak` for the marking.
The subcategory is full, so its arrows need not preserve free generators.
Only the functor taking a map to its replacement uses the generators.
-/
namespace WeakUnits.Cells.FreeComparison

open WeakUnits.Ordinary WeakUnits.CutMaps WeakUnits.Rezk WeakUnits.Tamsamani
open WeakUnits.Coreflection WeakUnits.Cells.StrictMap

universe u

/-- The relative category with the recursive marking in all dimensions. -/
def ambient : Ordinary.Relative.{u+1,u} where
  Obj := {A : Four.{u} // Coherent A}
  Hom A B := {f : StrictMap A.val B.val // Unital f}
  one A := ⟨ident A.val, unital_id _⟩
  mul f g := ⟨f.val.seq g.val, unital_seq f.property g.property⟩
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl
  weak f := Weak f.val

theorem weak_one (A : ambient.{u}.Obj) : ambient.weak (ambient.one A) :=
  weak_id A.property

theorem laws : WeakLaws ambient.{u} where
  compose := by
    intro A B C f g hf hg
    exact weak_seq C.property hf hg
  cancel := by
    intro A B C f g hg hfg
    exact weak_cancel hg hfg

/-- A presentation with free layers in degrees one through three and
a bijection in degree four over each lifted boundary. -/
def Resolved (A : ambient.{u}.Obj) : Prop :=
  ∃ (X : Four.{u}) (P : Resolution X), P.source = A.val

def resolved := full ambient.{u} Resolved

def inclusion : RelFun resolved.{u} ambient := incl ambient Resolved

variable {A B : Four.{u}} {f : StrictMap A B}

/-- Naturality and reflection of units by the projection suffice to
prove unitality of replacement. -/
theorem replacement_unital (hf : Unital f) : Unital (replacement f) := by
  apply unital_of_projection (resolve B)
  rw [StrictMap.natural]
  exact unital_seq (projection_unital _) hf

theorem replacement_weak (c : Coherent A) (d : Coherent B) (hf : Weak f) :
    Weak (replacement f) := by
  apply weak_cancel (projection_weak (resolve B) d)
  rw [StrictMap.natural]
  exact weak_seq d (projection_weak _ c) hf

/-- Functorial resolution on the category of coherent structures. -/
def R : RelFun ambient.{u} ambient where
  obj X := ⟨(resolve X.val).source, X.property.lift _⟩
  map f := ⟨replacement f.val, replacement_unital f.property⟩
  one X := Subtype.ext (replacement_id X.val)
  mul f g := Subtype.ext (replacement_seq f.val g.val)
  weak := by
    intro X Y f hf
    exact replacement_weak X.property Y.property hf

theorem hits (X : ambient.{u}.Obj) : Resolved (R.obj X) :=
  ⟨X.val, resolve X.val, rfl⟩

/-- The projection is a weak comparison natural in every unital strict map. -/
def ε : Leg (restrict R.{u} (fun _ => True)) (restrict (.identity ambient) (fun _ => True)) where
  atObj X := ⟨projection (resolve X.val), projection_unital _⟩
  we X := projection_weak _ X.property
  square e _ := Subtype.ext (StrictMap.natural e.arrow.val)

/-- Resolution with codomain restricted to the full subcategory. -/
def resolutionFunctor : RelFun ambient.{u} resolved :=
  resolveInto ambient Resolved R hits

theorem resolved_chain :
    NaturalChain (inclusion.{u}.follow resolutionFunctor) (.identity resolved) :=
  source_chain ambient Resolved R hits ε

theorem ambient_chain :
    NaturalChain (resolutionFunctor.{u}.follow inclusion) (.identity ambient) :=
  target_chain ambient Resolved R hits ε

/-- Inclusion induces an equivalence on the ordinary localizations. -/
theorem ordinary_equivalence : Ordinary.Equivalence inclusion.{u}.induced :=
  ordinary ambient Resolved R hits ε

theorem ordinary_inverse_equivalence : Ordinary.Equivalence resolutionFunctor.{u}.induced :=
  ordinary_inverse ambient Resolved R hits ε

/-- Both relative nerve composites admit homotopies to their respective
identities, natural in the horizontal and vertical simplicial indices. -/
theorem bisimplicial_equivalence :
    Nonempty (VerticalHomotopy
      ((nerveMap inclusion.{u}).comp (nerveMap resolutionFunctor)) (Tamsamani.Hom.id _)) ∧
    Nonempty (VerticalHomotopy
      ((nerveMap resolutionFunctor.{u}).comp (nerveMap inclusion)) (Tamsamani.Hom.id _)) :=
  nerve_equivalence ambient Resolved R hits ε laws

/-- The same comparisons give a bijection on path classes of diagrams
over an arbitrary product of two thin test categories. -/
theorem test_equivalence (J K : Thin) :
    Function.Injective (Rezk.induced inclusion.{u} J K) ∧
    Function.Surjective (Rezk.induced inclusion.{u} J K) := by
  have l : Function.LeftInverse (Rezk.induced resolutionFunctor.{u} J K)
      (Rezk.induced inclusion J K) := by
    intro x
    exact Quotient.inductionOn x fun A => Quotient.sound (resolved_chain.tests A)
  have r : Function.RightInverse (Rezk.induced resolutionFunctor.{u} J K)
      (Rezk.induced inclusion J K) := by
    intro x
    exact Quotient.inductionOn x fun A => Quotient.sound (ambient_chain.tests A)
  exact ⟨l.injective,r.surjective⟩

end WeakUnits.Cells.FreeComparison
