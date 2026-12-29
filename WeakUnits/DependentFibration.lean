module
public import WeakUnits.DependentLifting

@[expose] public section

/-! # Dependent operations preserve horn fibrations along a horn fibration -/
namespace WeakUnits.Pasting.Frobenius
open Theta (times)
open Cylinder (const)
open PathObject Horn
open Fillers (inc)
noncomputable section
variable {A B C T E X Y Z : Simp} {U R : Sub T} {n m k : Nat}
variable {p : Map E B} {b : Map T B}

theorem preserves_horns {q : Map X Y} (a : Fills p) (c : Fills q) :
    Fills (applyMap p q) := by
  intro n i l k
  apply (lifting (U := horn n i) q).mpr
  intro u
  have h : Fills (Fork.first u p) := fun n j t g => Fork.liftsFirst (a n j t g)
  exact Classifier.arbitrary c _ (Boxes.total (anodyne_horn (Fork.first u p) h l k))

theorem along_subobject {q : Map X Y} (a : Fills p) (c : Fills q)
    (t : Vertical.Anodyne U.asPart) (b : Map T B) :
    Lifts q (inc (over b p U)) :=
  (lifting q).mp (Classifier.arbitrary (preserves_horns a c) _ (Boxes.total t)) b

def transpose (f : Map (Fork.obj b p) X) : Map T (dep p X) :=
  (curry (U := full T) (b := b) (p := p) f.partial).global

def substitute (p : Map E B) (i : Map A T) (b : Map T B) :
    Map (Fork.obj (i.thenMap b) p) (Fork.obj b p) :=
  Fork.pair ((Fork.first _ _).thenMap i) (Fork.last _ _) (fun z => z.meet)

theorem natural_base (i : Map A T) (f : Map (Fork.obj b p) X) :
    i.thenMap (transpose f) = transpose ((substitute p i b).thenMap f) :=
  Map.ext fun z => Operation.ext rfl fun u _ _ _ =>
    congrArg f.app (Fork.Pair.ext (i.natural u z).symm rfl)

theorem natural_target (q : Map X Y) (f : Map (Fork.obj b p) X) :
    (transpose f).thenMap (applyMap p q) = transpose (f.thenMap q) := rfl

end
end WeakUnits.Pasting.Frobenius
