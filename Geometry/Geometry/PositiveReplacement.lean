module
public import Geometry.RestrictFibrant
public import WeakUnits.RowFactorization

@[expose] public section

/-! # A single injective replacement on the product of the two indexing categories -/

namespace WeakUnits.Geometry.Sites.Diagrams
open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
open Theta Theta.Site
open Theta.Indexed (Target Change Source SourceMap opposite)
variable {J : Type} [Category.{0} J] {I : Theta.Cat}

open Theta.Positive
variable {W : Wide I} {R S : Target (Index J) (Augmented.cat W)}
    {T : J ⥤ PositiveDiagram W}

open Theta.Indexed.JointSite (bundle view rows atPair)

def packed (A : J ⥤ PositiveDiagram W) := bundle (extend A)

def joint (A : J ⥤ PositiveDiagram W) := view (Row.fibrantModel (packed A))

def replacement (A : J ⥤ PositiveDiagram W) := restrictIndex (joint A)

def unit (A : J ⥤ PositiveDiagram W) : A ⟶ replacement A :=
  intoRestriction (rows (Row.replace (packed A)))

theorem replacement_fibrant (h : ∀ x t, SSet.KanComplex ((T.obj x).obj t)) :
    PositiveFibrant (replacement T) := by
  have k : ∀ z, Pasting.KanObject ((packed T).obj z) := by
    rintro (_|⟨x,(_|t)⟩)
    · exact Pasting.discrete_kan _
    · exact Pasting.discrete_kan _
    exact Small.kan_iff.mp (h x (op t))
  apply restrict_fibrant (R := joint T)
  apply Theta.Indexed.JointSite.injective
  exact Row.replace_fibrant k

theorem unit_mono (A : J ⥤ PositiveDiagram W) : Mono (unit A) := by
  refine (NatTrans.mono_iff_mono_app _).mpr fun x =>
    (NatTrans.mono_iff_mono_app _).mpr fun t =>
      (NatTrans.mono_iff_mono_app _).mpr fun k => (mono_iff_injective _).mpr ?_
  exact Row.replace_mono (packed A) (atPair x (some t.unop)) k.unop.len

theorem unit_equivalence (A : J ⥤ PositiveDiagram W) (x : J) (t : (Pos W)ᵒᵖ) :
    Large.IsHomotopyEquivalence (((unit A).app x).app t) :=
  Small.equivalence.mpr (Row.replace_equiv (packed A) (atPair x (some t.unop)))

theorem unit_weak (A : J ⥤ PositiveDiagram W) (x : J) (t : (Pos W)ᵒᵖ) :
    Small.weak (((unit A).app x).app t) :=
  (Small.weak_iff _).mpr (Pasting.KanTest.of_equiv (Small.equivalence.mp (unit_equivalence A x t)))

end
end WeakUnits.Geometry.Sites.Diagrams
