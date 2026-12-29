module
public import WeakUnits.LabelledReplacements
public import WeakUnits.AcyclicResolution
public import WeakUnits.DiscreteKan

@[expose] public section

/-! # Families of compatible arrows over a strict functor -/
namespace WeakUnits.Cells.Native.Globular
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal)
open Realization (Pointwise insert realize)
open Pasting (HEquiv Simp Map TrivialFibration simplex discrete)
open Rect.Multi (truncated)
noncomputable section
variable {n m k : Nat} {A B D : Model n}

namespace Replacement
open Parameters (Maps const compose)
open Pasting.Fork (first last)
variable {X : Replacement A} {Y : Replacement B} {Z : Replacement D}

abbrev constantAction (A B : Model n) :
    Pasting.Map (Pasting.discrete (Arrow A B)) ((A.val.real .unit).maps (B.val.real .unit)) :=
  ⟨fun f => const _ (Arrow.send f),fun _ _ => rfl⟩

abbrev hom (X : Replacement A) (Y : Replacement B) :=
  Pasting.Fork.obj ((constantAction A B).thenMap (Y.inc.out _)) (X.inc.into Y.obj)

abbrev forget (X : Replacement A) (Y : Replacement B) :
    Pasting.Map (hom X Y) (Pasting.discrete (Arrow A B)) := first _ _

abbrev applyMap (X : Replacement A) (Y : Replacement B) :
    Pasting.Map (hom X Y) (X.obj.maps Y.obj) := last _ _

def square (X : Replacement A) (Y : Replacement B) :
    Pasting.Map (hom X Y) (Comparisons.squares X.comparison Y.comparison) :=
  Pasting.Fork.pair ((forget X Y).thenMap (constantAction A B)) (applyMap X Y)
    (fun t => t.meet)

theorem trivial (X : Replacement A) (Y : Replacement B) :
    TrivialFibration (forget X Y) :=
  Pasting.Fork.first_trivial (Comparisons.restriction X.comparison Y.complete.fibrant.injective)

theorem kan (X : Replacement A) (Y : Replacement B) : Pasting.KanObject (hom X Y) := by
  intro S U V i h a
  obtain ⟨q,e⟩ := Pasting.discrete_kan (Arrow A B) i h (a.post (forget X Y))
  obtain ⟨l,c,_⟩ := trivial X Y i a q e.symm
  exact ⟨l,c⟩

abbrev over (X : Replacement A) (Y : Replacement B) (f : Arrow A B) :=
  (Pasting.Arc.fibre (forget X Y) f).toSimp

theorem choices (X : Replacement A) (Y : Replacement B) (f : Arrow A B) :
    Pasting.Fillers.Acyclic (over X Y f) :=
  Pasting.Fillers.acyclic_fibre (trivial X Y) f

def one (X : Replacement A) (m : Nat) : (hom X X).obj m := by
  refine ⟨Arrow.id A,const _ (Transform.id X.obj),?_⟩
  exact congrArg (fun q => const (simplex m) (Transform.thenMap q X.inc)) (Arrow.identity A)

def mul (x : (hom X Y).obj m) (y : (hom Y Z).obj m) : (hom X Z).obj m := by
  refine ⟨Arrow.seq x.fst y.fst,compose x.snd y.snd,?_⟩
  refine Eq.trans ?_ (Comparisons.join ((square X Y).app x) ((square Y Z).app y)).meet
  exact congrArg (fun q => const (simplex m) (Transform.thenMap q Z.inc))
    (Arrow.compose x.fst y.fst)

end Replacement
end
end WeakUnits.Cells.Native.Globular
