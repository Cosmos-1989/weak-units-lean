module
public import Geometry.FullRelativeImage
public import Geometry.ReflectiveLocalization

@[expose] public section

/-! # Localization at the unit components or at all arrows inverted by the reflection -/

namespace WeakUnits.Geometry.Localization
open CategoryTheory Opposite Categories Bisimplicial MonoidalCategory MonoidalClosed
open scoped Simplicial
noncomputable section
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {T K : SSet.{1}}
open Rezk.Kan hiding pre post
open Joyal.Marked (Inverts ExtensionTest IsLocalization inverting)
open SimplicialHo (Inverses Categorical Pair diagrams Related)

open Joyal.Image (Linked Range Onto)
open Joyal.Prism (atPoint endAt Good)
variable [(weak C).IsMultiplicative] [(weak D).IsMultiplicative]
open Joyal.Image (FullImage Essential into incl)

open Joyal.Image (Reflection)
variable {R : RelFun C D} {I : RelFun D C}

/-- The actual images of the specified ordinary arrows, with no closure operation. -/
def onArrows (M : MorphismProperty (Base C)) (e : (quasi C) _⦋1⦌) :=
  ∃ (a b : Base C) (f : a ⟶ b), M f ∧
    (quasiUnit C).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = e

def inverted (R : RelFun C D) (e : (quasi C) _⦋1⦌) :=
  Joyal.IsoEdge (X := quasi D) ((inducedQuasi R).app _ e)

def reflected (R : RelFun C D) : MorphismProperty (Base C) :=
  (weak D).inverseImage (localizer R).functor

theorem inverts_reflected (R : RelFun C D) :
    Joyal.Marked.Inverts (onArrows (reflected R)) (inducedQuasi R) := by
  rintro _ ⟨a,b,f,h,rfl⟩
  change Joyal.IsoEdge (X := quasi D)
    ((quasiUnit C ≫ inducedQuasi R).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
  rw [quasiUnit_natural]
  exact (isLocalization D).arrows _ h

namespace ReflectionData
variable (d : ReflectionData R I)

def Units (e : (quasi C) _⦋1⦌) :=
  ∃ x : Base C, (quasiUnit C).app (op ⦋1⦌) (ComposableArrows.mk₁ (d.unit.app x)) = e

def Regular := ∀ x : Base C, reflected R (d.unit.app x)

include d in
theorem factors [T.Quasicategory] (f : quasi C ⟶ T) (h : Joyal.Marked.Inverts d.Units f) :
    Related f (inducedQuasi R ≫ inducedQuasi I ≫ f) := by
  obtain ⟨p,e,l,r⟩ := descended R I d.unit
  have g : Good (p ≫ f) := by
    apply (Joyal.Image.onto_test (quasiUnit_onto C) _).mp
    rw [← Category.assoc,e]
    intro v
    obtain ⟨x,rfl⟩ := CategoryTheory.nerveEquiv.symm.surjective v
    exact h _ ⟨x,(at_unit R I d.unit x).symm⟩
  have a := Joyal.related_post l f
  have b := Joyal.related_post r f
  rw [Category.id_comp,Category.assoc] at a
  rw [Category.assoc,Category.assoc] at b
  exact Joyal.Image.join a (Joyal.Image.join (Joyal.Inv.related _ g) b)

include d in
theorem criterion {W : (quasi C) _⦋1⦌ → Prop} (w : Joyal.Marked.Inverts W (inducedQuasi R))
    (u : ∀ e, d.Units e → W e) :
    Reflection W (inducedQuasi R) (inducedQuasi I) :=
  ⟨w,relative_unit I R d.comparison d.inverse,
    fun f h => d.factors f fun e m => h e (u e m)⟩

omit [(weak D).IsMultiplicative] in
theorem Regular.to_reflected (h : d.Regular) (e) (k : d.Units e) :
    onArrows (reflected R) e := by
  obtain ⟨x,rfl⟩ := k
  exact ⟨_,_,_,h x,rfl⟩

theorem Regular.reflection (h : d.Regular) :
    Reflection (onArrows (reflected R)) (inducedQuasi R) (inducedQuasi I) :=
  d.criterion (inverts_reflected R) (h.to_reflected d)

theorem Regular.units (h : d.Regular) : IsLocalization d.Units (inducedQuasi R) := by
  let _ := isQuasi D
  exact (d.criterion (fun e k => inverts_reflected R e (h.to_reflected d e k))
    (fun _ => id)).localization

theorem Regular.all (h : d.Regular) : IsLocalization (inverted R) (inducedQuasi R) := by
  let _ := isQuasi D
  exact (d.criterion (fun _ => id) (fun e k =>
    inverts_reflected R e (h.to_reflected d e k))).localization

end ReflectionData

end
end WeakUnits.Geometry.Localization
