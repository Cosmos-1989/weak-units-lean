module
public import WeakUnits.VariableVertexTest

@[expose] public section

/-! # Taking sections over every simplex commutes with all presheaf operators -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}

namespace Family

theorem square (M : Family B) (a : C.hom i j) :
    (M.space.act a).thenMap (M.proj.val i) =
      (M.proj.val j).thenMap ((B.obj M.parameter).act a) :=
  Map.ext (M.proj.natural a)

def sectionRows (M : Family B) : Indexed.Target (shape C) delta where
  obj i := lifts (M.proj.val i)
  res a := liftMap _ _ (M.square a)
  one x := Pair.ext ((B.obj M.parameter).ident x.left) (Map.ext fun _ => M.space.ident _)
  mul u v x := Pair.ext ((B.obj M.parameter).comp u v x.left)
    (Map.ext fun _ => M.space.comp u v _)

def values (M : Family B) : IndexedFamily B Ready where
  parameter := M.parameter
  rows := sectionRows M
  proj i := project (M.proj.val i)
  over _ := rfl
  good i := ⟨project_injective (M.kan i),project_cartesian (M.kan i)⟩

def induced {M N : Family B} (f : M.Hom N) : (values M).Hom (values N) where
  base := f.base
  val i := liftMap _ _ (f.square i)
  natural u := Transform.ext fun _ _ x =>
    Pair.ext ((B.map f.base).natural u x.left) (Map.ext fun _ => f.val.natural u _)
  over _ := rfl

theorem values_iff {M N : Family B} (f : M.Hom N) :
    IndexedFamily.Weak (induced f) ↔ Weak f := by
  refine (on_ready _).trans (and_congr_right fun _ => ?_)
  exact forall_congr' fun i => forall_congr' fun x => lift_iff _ _ (f.square i) x

end Family

def takeSections (B : Bases J C) : RelFun (families B) (systems B Ready) where
  obj := Family.values
  map := Family.induced
  one M := IndexedFamily.Hom.ext rfl fun _ => Transform.ext fun _ _ x =>
    Pair.ext (SmallObject.apply_eq (B.one M.parameter) x.left) rfl
  mul f g := IndexedFamily.Hom.ext rfl fun _ => Transform.ext fun _ _ x =>
    Pair.ext (SmallObject.apply_eq (B.mul f.base g.base) x.left) rfl
  weak f := (Family.values_iff f).mpr

end
end WeakUnits.Theta.Bisimplex.Total.Families
