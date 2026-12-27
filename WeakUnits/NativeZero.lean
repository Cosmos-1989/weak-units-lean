module
public import WeakUnits.NativeCriterion
public import WeakUnits.DiscreteRestriction
public import WeakUnits.PowerPresentations
public import WeakUnits.TopCriterion

@[expose] public section

/-! # The realization of a set and its exact map test -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres
variable {B C : Type} {n d directions : Nat} {S : Signature B d directions} {T : Signature C d directions}
    {f : FaceMap S T} {i j : Fin directions} {a b c : B}
noncomputable section

open Theta.Positive Family
namespace Native

namespace Labels
open Realization (insert realize send marked Pointwise)
open Pasting (HEquiv discrete_kan)
variable {N : System S (site 0)} {L : System T (site 0)}
    {p : Map f N L} {D : FamilyOf N} {E : FamilyOf L}

def ground (I : Type) := (Site.discrete (theta 0) I).const

theorem complete_ground (I : Type) : Outer.CompleteSegal (ground I) := by
  refine ⟨DiscreteTarget.segal ?_,trivial⟩
  intro z
  have e : (Support.thetaSystem 0).core z = Site.full _ :=
    Part.ext fun _ => Iff.rfl
  rw [e]
  exact UniqueOn.refl _ _

abbrev value (N : System S (site 0)) (a : B) := (N.atShape (theta 0).pt).X a

def groundLabel (N : System S (site 0)) (a : B) :
    Mor (N.space a) (restrict (site 0) (ground (value N a))) where
  val x := by cases x; exact Pasting.identity _
  natural := by
    intro x y m g t r
    cases x
    cases y
    cases g
    exact N.unit r

theorem ground_equivalence (D : FamilyOf N) (a : B) (x) :
    HEquiv (((insert (D a)).val x)) := by
  let k := complete_ground (value N a)
  have l := Realization.empty_test (D a) _ (groundLabel N a).plain
  obtain ⟨r,e⟩ := (Realization.adjoints _ k _).mpr l
  have w : (groundLabel N a).Weak := by
    rintro ⟨⟩
    exact ⟨Pasting.identity _,.refl _,.refl _⟩
  have b := (Realization.pointwise_iff (D a) k l e).mpr (Realization.zero w _)
  exact HEquiv.cancel_right (b x) ((congrArg HEquiv
    (congrArg (fun q => Mor.val q x) e)).mpr (w x))

theorem last_layer (h : Preserves p D E) :
    EquivAll h ↔ ∀ a, Function.Injective ((p.atShape (theta 0).pt).val a) ∧
        Function.Surjective ((p.atShape (theta 0).pt).val a) := by
  have w (a) := Pasting.test_discrete ((send (arrowAt h a)).val (theta 0).pt)
    ((p.atShape (theta 0).pt).val a)
    (object_kan (Realization.complete _).fibrant.injective _)
    (ground_equivalence D a (theta 0).pt) (ground_equivalence E (f.map a) (theta 0).pt)
    (fun t => congrArg _ (congrArg (fun g : Mor (N.space a) (restrict (site 0) (realize (E (f.map a)))) =>
      (Mor.val g (theta 0).pt).app (m := 0) t)
      (Realization.natural (arrowAt h a))))
  refine ⟨fun k a => (w a).mp (k a _),?_⟩
  rintro b a ⟨⟩
  exact (w a).mpr (b a)

end Labels
end Native
end
end WeakUnits.Cells
