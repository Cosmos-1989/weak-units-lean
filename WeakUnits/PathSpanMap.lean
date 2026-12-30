module
public import WeakUnits.PathSpanEquivalence

@[expose] public section

/-! # Functoriality of the common model in commutative maps of cospans -/
namespace WeakUnits.Theta.Positive.CommonSpan
open Site SmallObject
open Pasting
open Direct.LabelPath (paths endAt)
noncomputable section
variable {C : Cat} {X Y Z T D : Pre C} {f : Transform X Z} {g : Transform Y Z}
def onPaths (z : Transform Z T) : Transform (paths Z) (paths T) where
  val x := Functions.post _ (z.val x)
  natural u _ := Map.ext fun _ => z.natural u _

theorem ends (z : Transform Z T) (i : Fin 2) :
    (onPaths z).thenMap (endAt T i) = (endAt Z i).thenMap z := rfl

variable {X' Y' Z' : Pre C} {f' : Transform X' Z'} {g' : Transform Y' Z'}
    (x : Transform X X') (y : Transform Y Y') (z : Transform Z Z')
    (e : f.thenMap z = x.thenMap f') (d : g.thenMap z = y.thenMap g')

def mapSpan (e : f.thenMap z = x.thenMap f') (d : g.thenMap z = y.thenMap g') :
    Transform (obj f g) (obj f' g') :=
  cone ((left f g).thenMap x) ((right f g).thenMap y) ((line f g).thenMap (onPaths z))
    ((congrArg (left f g).thenMap e.symm).trans
      (congrArg (fun t => Transform.thenMap t z) (start f g)))
    ((congrArg (right f g).thenMap d.symm).trans
      (congrArg (fun t => Transform.thenMap t z) (finish f g)))

include e d

theorem natural_left : (mapSpan x y z e d).thenMap (left f' g') = (left f g).thenMap x := rfl
theorem natural_right : (mapSpan x y z e d).thenMap (right f' g') = (right f g).thenMap y := rfl
theorem natural_line :
    (mapSpan x y z e d).thenMap (line f' g') = (line f g).thenMap (onPaths z) := rfl

omit e d in
theorem ident (f : Transform X Z) (g : Transform Y Z) :
    mapSpan (f := f) (g := g) (f' := f) (g' := g)
      (Transform.id _) (Transform.id _) (Transform.id _) rfl rfl = Transform.id _ :=
  ext rfl rfl rfl

end
end WeakUnits.Theta.Positive.CommonSpan
