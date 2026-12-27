module
public import WeakUnits.RecursiveUnitPath
public import WeakUnits.NativeTruncated
public import WeakUnits.NativeEquivalence

@[expose] public section

/-! # Recursive quasi-unitality and the four successive hom equivalences -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive
namespace Native
variable {J : Cat} {W : Wide J} {X Y Z : Shape J} {x y z : J.Obj}
    {A : Layer S} {A' : Layer T}

namespace FourNerve
variable {U V L : Four.{0}} (u : StrictMap U V) (v : StrictMap V L)

open Labels (FamilyOf down Correct Related)
open Labels.Arrays (LayerTest)
open Rect.Prolong.Tables (ProductCompatible)

theorem basis {M : System S (site 0)} (D : FamilyOf M) : ProductCompatible D :=
  Assembly.zero D (fun b => Realization.insert (D b)) (Labels.ground_equivalence D)
    (fun _ _ => Pasting.discrete_kan _)
    (fun _ _ => object_kan (Realization.complete _).fibrant.injective _)

/-- Tests on the strict nerve: composition preserves the lower marks,
the realized binary operations admit weak units and the outer marks
pick out their classes. No comparison of realized homs is required. -/
structure QuasiUnital (U : Four.{0}) : Prop where
  level₃ : LayerTest (n := 0) (N := last U) (h := by decide) (D₃ U) (basis (D₄ U))
  level₂ : LayerTest (n := 1) (N := third U) (h := by decide) (D₂ U) level₃.products
  level₁ : LayerTest (n := 2) (N := second U) (h := by decide) (D₁ U) level₂.products
  level₀ : LayerTest (n := 3) (N := first U) (h := by decide) (D₀ U) level₁.products

namespace QuasiUnital
variable (p : QuasiUnital U)
include p

theorem comparisons : HomComparison U :=
  ⟨p.level₀.correct,p.level₁.correct,p.level₂.correct,p.level₃.correct⟩

theorem products : ProductCompatible (D₀ U) := p.level₀.products

theorem truncated : (topRim 3).ZeroFibres (real U) := p.comparisons.truncated

theorem localTest {u : StrictMap U V} (e : StrictMap.Unital u) (q : QuasiUnital V) :
    Realization.Pointwise (action e) ↔ StrictMap.LocalTest u :=
  local_test e p.comparisons q.comparisons

end QuasiUnital

end FourNerve
end Native
end
end WeakUnits.Cells
