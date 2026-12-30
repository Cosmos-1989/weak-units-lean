module
public import WeakUnits.DirectRepresentative
public import WeakUnits.BinaryRealization
public import WeakUnits.TranslationEquivalence

@[expose] public section

/-! # Inverting a product comparison in the presheaf mapping space -/
namespace WeakUnits.Theta.Positive.RealizedProduct
open Pasting (Arrow HEquiv Homotopic)
open Pasting.Translation (hold evaluate flip cancel)
open Pasting.Coordinates (joint)
open Rect.Direct (component)
noncomputable section
variable {C : Cat} {X Y Z W : Pre C} {p : Transform W X} {q : Transform W Y}

/-- Both inverse identities hold in the mapping spaces of diagrams. -/
structure Inverse (f : Transform X Y) where
  map : Transform Y X
  left : (X.maps X).cls (f.thenMap map).plain = (X.maps X).cls (Transform.id _).plain
  right : (Y.maps Y).cls (map.thenMap f).plain = (Y.maps Y).cls (Transform.id _).plain

def inverse {f : Transform X Y} (x : InjectiveFibrant X) (y : InjectiveFibrant Y)
    (h : ∀ t, HEquiv (f.val t)) : Inverse f :=
  let r := Rect.Direct.inverse x y h
  ⟨r.choose,r.choose_spec.2.1,r.choose_spec.2.2⟩

/-- Every choice of diagram inverse determines the same component. -/
theorem unique {f : Transform X Y} (h : ∀ t, HEquiv (f.val t)) (k : InjectiveFibrant X)
    (a b : Inverse f) : (Y.maps X).cls a.map.plain = (Y.maps X).cls b.map.plain :=
  (Entire.into_equiv h k).one (a.left.trans b.left.symm)

def fixed (Y : Pre C) (x : (X.obj C.pt).obj 0) : Transform Y X where
  val t := hold (Y.obj t) ((X.act (C.last t)).app x)
  natural := by
    intro i j k f _
    refine Eq.trans ?_ ((X.act f).natural (Arrow.drop k) _).symm
    exact congrArg (fun z => (X.obj i).constant z k)
      (((X.comp f _ x).trans (congrArg (fun g => (X.act g).app x) (C.unique _))).symm)

end
end WeakUnits.Theta.Positive.RealizedProduct
