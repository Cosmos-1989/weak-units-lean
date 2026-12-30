module
public import Geometry.LocalizedTargetArrows
public import Geometry.PositiveSiteLifting
public import WeakUnits.PositiveDerivedMaps

@[expose] public section

/-! # The relative category of all simplicial presheaves on a positive site -/
namespace WeakUnits.Geometry.Sites.PureAmbient
open CategoryTheory Opposite Categories
open scoped Simplicial
open Theta Positive
open Ordinary (Relative RelFun)
noncomputable section
variable {I : Theta.Cat} {W : Wide I} {A B Z : PositiveDiagram W}
def diagrams (W : Wide I) : Relative.{1,0} where
  toCategory := Categories.read (PositiveDiagram W)
  weak f := ∀ t, Small.weak (f.app t)

theorem weak_iff (f : A ⟶ B) : (diagrams W).weak f ↔
    ∀ i, Pasting.KanTest ((readPositiveMap f).val i) :=
  ⟨fun k t => (Small.weak_iff _).mp (k (op t)),
    fun k t => (Small.weak_iff _).mpr (k t.unop)⟩

def readAll (W : Wide I) : RelFun (diagrams W) (Derived.all W) where
  obj := readPositive
  map := readPositiveMap
  one _ := Mor.ext fun _ _ _ => rfl
  mul _ _ := Mor.ext fun _ _ _ => rfl
  weak f := (weak_iff f).mp

theorem saturated (W : Wide I) : Relative.Saturated (diagrams W) :=
  Relative.Saturated.of_detects (Derived.saturated W) (readAll W)
    (fun f => (weak_iff f).symm)

scoped instance mult (W : Wide I) : (weak (diagrams W)).IsMultiplicative where
  id_mem X := (weak_iff ((diagrams W).one X.val)).mpr fun _ =>
    Pasting.KanTest.of_equiv ⟨Pasting.identity _,.refl _,.refl _⟩
  comp_mem f g u v := (weak_iff ((diagrams W).mul f g)).mpr fun i =>
    Pasting.KanTest.comp ((weak_iff f).mp u i) ((weak_iff g).mp v i)

theorem detects (W : Wide I) : Localization.ExactMarks (diagrams W) :=
  Localization.exact_marks (saturated W)

end
end WeakUnits.Geometry.Sites.PureAmbient
