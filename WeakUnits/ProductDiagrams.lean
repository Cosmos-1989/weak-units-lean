module
public import WeakUnits.SumPresentations
public import WeakUnits.ProductMarking

@[expose] public section

/-! # Products of marked diagrams and complete Segal targets -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Assembly
noncomputable section
open Pasting (SimpIso)
open Pasting.Families (pi)
variable {I : Type} {E F : I → Space W} {Y : I → Pre C}
    {B : Collapses C}

def prod (E : I → Space W) : Space W where
  obj x := pi (fun i => (E i).obj x)
  act f h := Pasting.Families.map (fun i => (E i).act f h)
  ident _ := funext fun i => (E i).ident _
  comp f g u v _ := funext fun i => (E i).comp f g u v _

abbrev fullProd (Y : I → Pre C) := Entire.diagram (prod (fun i => Entire.whole (Y i)))

def proj (E : I → Space W) (i : I) : Mor (prod E) (E i) :=
  ⟨fun _ => Pasting.Families.atCoord _ i,fun _ _ _ => rfl⟩

def project (Y : I → Pre C) (i : I) : Transform (fullProd Y) (Y i) :=
  Entire.transform (proj (fun j => Entire.whole (Y j)) i)

def gather (r : ∀ i, Transform X (Y i)) : Transform X (fullProd Y) where
  val x := ⟨fun t i => ((r i).val x).app t,fun u t => funext fun i => ((r i).val x).natural u t⟩
  natural f t := funext fun i => (r i).natural f t

def pack (Y : I → Pre C) (W : Wide C) :
    Boundary.Pack (Boundary.closed W (fullProd Y)) (fun i => Boundary.closed W (Y i)) where
  proj := project Y
  key _ := Pasting.identity _
  fixed _ _ := rfl
  over _ := fun _ => rfl
  ext _ h := funext h
  assemble _ t _ := ⟨t,rfl,fun _ => rfl⟩

theorem injective (k : ∀ i, InjectiveFibrant (Y i)) :
    InjectiveFibrant (fullProd Y) := by
  intro P Q f a b r
  have s (i : I) := k i f a b (r.thenMap (project Y i))
  exact ⟨gather (fun i => (s i).choose),Transform.ext fun x n t =>
    funext fun i => congrArg (fun z => ((Transform.val z x).app (m := n) t)) (s i).choose_spec⟩

open Outer (CompleteSegal)
theorem complete {Y : I → Pre (theta n)} (k : ∀ i, CompleteSegal (Y i)) :
    CompleteSegal (fullProd Y) := by
  have g (i : I) := Boundary.good (k i).fibrant (site n)
  have d := (pack Y (site n)).good g
  exact ⟨⟨injective (fun i => (k i).fibrant.injective),
    fun x => (exact_mapping _).mp (Outer.Action.of_closed d x)⟩,
    (pack Y (site n)).total g (fun i => (k i).complete)⟩

def productMarks (A : ∀ i, Marking B (E i)) : Marking B (prod E) :=
  ⟨fun j t => ∀ i, (A i).has j (t i)⟩

def productMap (p : ∀ i, Mor (E i) (restrict W (Y i))) :
    Mor (prod E) (restrict W (fullProd Y)) where
  val x := Pasting.Families.map (fun i => (p i).val x)
  natural f h t := funext fun i => (p i).natural f h (t i)
end
end Assembly

end Positive
end WeakUnits.Theta
