module
public import WeakUnits.DiagonalDescentTest
public import WeakUnits.InjectiveFill
public import WeakUnits.SmallKanDetection

@[expose] public section

/-! # A functorial Kan model of the homotopy type of a small simplicial set

Apply injective replacement on the one-object terminal site. The unit is
monic and restriction along it is a trivial fibration for every Kan target.
-/
namespace WeakUnits.Pasting.Shape
open WeakUnits.Theta Site Positive Entire Bisimplex.Constant
noncomputable section
variable {X Y Z : Simp}

def empty : Empty → SmallObject.Test base := fun e => nomatch e

def constantNat (f : Map X Y) : Transform (constantPre X) (constantPre Y) :=
  ⟨fun _ => f,fun _ _ => rfl⟩

def obj (X : Simp) := (Fill.obj empty (constantPre X)).obj ()
def map (f : Map X Y) : Map (obj X) (obj Y) := (Fill.map empty (constantNat f)).val ()
def unit (X : Simp) : Map X (obj X) := (Fill.η empty (constantPre X)).val ()

theorem kan (X : Simp) : KanObject (obj X) := Site.object_kan (Fill.fibrant empty (constantPre X)) ()
theorem mono (X : Simp) (n : Nat) : Function.Injective (@(unit X).app n) :=
  Fill.mono empty (constantPre X) () n

theorem map_id (X : Simp) : map (identity X) = identity (obj X) :=
  congrArg (fun a => a.val ()) (Fill.map_id empty (constantPre X))

theorem map_comp (f : Map X Y) (g : Map Y Z) :
    map (f.thenMap g) = (map f).thenMap (map g) :=
  congrArg (fun a => a.val ()) (Fill.map_seq empty (constantNat f) (constantNat g))

theorem natural (f : Map X Y) : (unit X).thenMap (map f) = f.thenMap (unit Y) :=
  congrArg (fun a => a.val ()) (Fill.natural empty (constantNat f))

theorem universal (X : Simp) (k : KanObject Z) : TrivialFibration (Functions.pre (unit X) Z) := by
  have a : InjectiveFibrant (constantPre Z) := point_injective k
  have w : TrivialFibration ((Fill.η empty (constantPre X)).into (constantPre Z)) :=
    Fill.universal empty (constantPre X) a (fun e => nomatch e)
  intro K U V u
  exact TrivialFibration.seq (TrivialFibration.seq
    (mapping (Fill.obj empty (constantPre X)) Z).symm.trivial w)
    (mapping (constantPre X) Z).trivial u

theorem tested (X : Simp) : KanTest (unit X) := fun k => HEquiv.of_trivial (universal X k)

theorem criterion (f : Map X Y) : HEquiv (map f) ↔ KanTest f := by
  constructor
  · intro e
    apply KanTest.cancel_right (tested Y)
    rw [← natural f]
    exact KanTest.comp (tested X) (KanTest.of_equiv e)
  intro h
  apply KanTest.detect _ (kan X) (kan Y)
  apply KanTest.cancel_left (tested X)
  rw [natural f]
  exact KanTest.comp h (tested Y)

end
end WeakUnits.Pasting.Shape
