module
public import WeakUnits.WalkingHorizontalAxis
public import WeakUnits.AxisOverAConstant
public import WeakUnits.HomsSegal

@[expose] public section

/-! # An arbitrary iterated boundary gives an injectively fibrant strict fibre -/
namespace WeakUnits.Theta.Positive.Outer.Axes
open Site Strings Boundary
open Pasting (Simp Map Arrow KanFibration KanObject TrivialFibration HEquiv SimpIso PartialMap)
open Support (thetaSystem)
noncomputable section
variable {n m : Nat} {Z : Simp}
variable {C : Cat} {W : Wide C} {S : Support C} {X : Pre C}
    {A : Boundary (restrict W X) Z}
def OverBase (A : Boundary (restrict W X) Z) :=
  ∀ {x y n} (f : C.hom x y) (t : (X.obj y).obj n),
    (A.proj x).app ((X.act f).app t) = (A.proj y).app t

/-- A single strict fibre over the chosen boundary, keeping every operator. -/
def atBoundary (A : Boundary (restrict W X) Z) (e : OverBase A) (z : Z.obj 0) : Pre C where
  obj x := (Pasting.Arc.fibre (A.proj x) z).toSimp
  act f := Pasting.Over.map _ _ (f := X.act f) (g := Pasting.identity Z)
    (fun t => e f t) rfl
  ident t := Subtype.ext (X.ident t.val)
  comp a b t := Subtype.ext (X.comp a b t.val)

abbrev fixed (d : A.Good S) := atBoundary A d.allMaps

def forget (d : A.Good S) (z : Z.obj 0) : Transform (fixed d z) X where
  val _ := (Pasting.Arc.fibre _ z).incl
  natural _ _ := rfl

theorem fixed_injective (d : A.Good S) (k : A.LiftsOver) (z : Z.obj 0) :
    InjectiveFibrant (fixed d z) := by
  intro P Q f m n v
  have h : FixedOver A z (v.thenMap (forget d z)) := fun t => ((v.val _).app t).property
  obtain ⟨w,e,l⟩ := k f m n z _ h
  let r : Transform Q (fixed d z) :=
    { val := fun x => ⟨fun u => ⟨_,e u⟩,fun i t => Subtype.ext ((w.val x).natural i t)⟩
      natural := fun u t => Subtype.ext (w.natural u t) }
  exact ⟨r,Transform.ext fun x _ t => Subtype.ext
    (congrArg (fun q => ((Transform.val q x).app t)) l)⟩

end
end WeakUnits.Theta.Positive.Outer.Axes
