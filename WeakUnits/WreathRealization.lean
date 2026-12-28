module
public import WeakUnits.ThetaToGrid
public import WeakUnits.CellwiseRepresentation
public import WeakUnits.FourPresentation
public import WeakUnits.RealizedDiagramSpans
public import WeakUnits.PresentedLocalization
public import WeakUnits.DirectLocalization

@[expose] public section

/-! # The realization and its strict section on the directly defined target -/

namespace WeakUnits.Theta.Direct
open Site Positive Positive.Rect
open Pasting (WeakMap HEquiv)
open Ordinary (RelFun DiagramInverses Zigzag)
open Tamsamani (DetectsWeak)
open Cells.Algebraic
noncomputable section
variable {n : Nat}
open Rezk Rezk.Kan
open Ordinary (LocalizedInverses)
open Rewriting.Construction.Tower.Replacement (models)
open Cells.Native.FourNerve (real)

theorem injective {T : Pre (theta n)} (h : Models T) : InjectiveFibrant T :=
  ((models_iff T).mp h).1.fibrant.injective

theorem weak_iff {X Y : (spaces n).Obj} (f : (spaces n).Hom X Y) :
    (spaces n).weak f ↔ ∀ i, HEquiv (f.val i) :=
  forall_congr' fun i => Pasting.weakMap_detect
    ((Pasting.cylinder_iff _).mpr (object_kan (injective X.property) i))
    ((Pasting.cylinder_iff _).mpr (object_kan (injective Y.property) i))

def forgetTest (n : Nat) : RelFun (spaces n) (Multi.diagrams (Models (n := n))) where
  obj x := x
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak {X Y} f := (weak_iff (X := X) (Y := Y) f).mp

theorem families {M : RelFun (spaces n) (spaces n)} (h : Zigzag (.identity _) M) :
    ∃ (p : HomotopyChange (P := Models) M.toFun (RelFun.identity (spaces n)).toFun)
      (q : HomotopyChange (P := Models) (RelFun.identity (spaces n)).toFun M.toFun),
      (∀ a, Related ((p.val a).thenMap (q.val a)) (Transform.id _)) ∧
      (∀ a, Related ((q.val a).thenMap (p.val a)) (Transform.id _)) :=
  HomotopyChange.both (fun _ => injective) (h.post (forgetTest n))

theorem space_laws (n : Nat) : WeakLaws (spaces n) := by
  rw [spaces_eq]
  exact Theory.model_laws _

theorem space_ids (n : Nat) : MG.Ids (spaces n) := by
  rw [spaces_eq]
  exact MG.globular_ids n

/-- The underlying presheaf and every component of a transformation
are unchanged by the two presentations of the tests. -/
def unpack (n : Nat) : RelFun (spaces n) (Multi.truncated n).source where
  obj X := ⟨X.val,(models_iff _).mp X.property⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak {X Y} f := (weak_iff (X := X) (Y := Y) f).mp

def pack (n : Nat) : RelFun (Multi.truncated n).source (spaces n) where
  obj X := ⟨X.val,(models_iff _).mpr X.property⟩
  map f := f
  one _ := rfl
  mul _ _ := rfl
  weak {X Y} f := (weak_iff (X := ⟨X.val,(models_iff _).mpr X.property⟩)
    (Y := ⟨Y.val,(models_iff _).mpr Y.property⟩) f).mpr

theorem unpack_pack (n) : (unpack n).follow (pack n) = .identity _ := rfl

theorem pack_unpack (n) : (pack n).follow (unpack n) = .identity _ := rfl

def forward : RelFun source (spaces 4) := realize.follow (pack 4)

def backward : RelFun (spaces 4) source := (unpack 4).follow choose

theorem underlying (A : source.Obj) : (forward.obj A).val = real A.val := rfl

theorem detects : DetectsWeak forward ∧ DetectsWeak backward := by
  constructor
  · intro X Y f
    exact (weak_iff (X := forward.obj X) (Y := forward.obj Y) (forward.map f)).trans
      (reflects.1 f)
  intro X Y f
  exact (reflects.2 ((unpack 4).map f)).trans (weak_iff (X := X) (Y := Y) f).symm

theorem diagrams : DiagramInverses forward backward :=
  ⟨theta_diagrams.1,(theta_diagrams.2.pre (unpack 4)).post (pack 4)⟩

theorem localization : LocalizedInverses forward backward :=
  diagrams.localize_both laws (space_laws 4) ids (space_ids 4)

end
end WeakUnits.Theta.Direct
