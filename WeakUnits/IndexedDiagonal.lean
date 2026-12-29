module
public import WeakUnits.IndexedStraightening

@[expose] public section

/-! # The diagonal works with varying simplex labels and arbitrary presheaf operators -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}
variable {P : Condition}

namespace IndexedFamily

def diagonal (M : IndexedFamily B P) : Pre C where
  obj i := diag (M.rows.obj i)
  act f := diagMap (M.rows.res f)
  ident t := M.rows.one t
  comp f g t := M.rows.mul f g t

def project (M : IndexedFamily B P) : Transform M.diagonal (B.obj M.parameter) where
  val i := total (M.proj i)
  natural a x := SmallObject.apply_eq (M.over a) x

def family (M : IndexedFamily B Ready) : Family B :=
  ⟨M.parameter,M.diagonal,M.project,fun i => total_fibration (M.good i).1 (M.good i).2⟩

def map {M N : IndexedFamily B P} (f : M.Hom N) : Transform M.diagonal N.diagonal where
  val i := diagMap (f.val i)
  natural u x := SmallObject.apply_eq (f.natural u) x

def induced {M N : IndexedFamily B Ready} (f : M.Hom N) : (family M).Hom (family N) :=
  ⟨f.base,map f,Transform.ext fun i _ x => SmallObject.apply_eq (f.over i) x⟩

theorem diagonal_iff {M N : IndexedFamily B Ready} (f : M.Hom N) :
    Family.Weak (induced f) ↔ Weak f := by
  refine Iff.trans (and_congr_right fun _ => ?_) (on_ready f).symm
  exact forall_congr' fun i => forall_congr' fun x => diag_iff (M.good i).1 (M.good i).2
    (N.good i).1 (N.good i).2 _ _ (f.over i) x

end IndexedFamily

def takeDiagonal (B : Bases J C) : RelFun (systems B Ready) (families B) where
  obj := IndexedFamily.family
  map := IndexedFamily.induced
  one _ := rfl
  mul _ _ := rfl
  weak f := (IndexedFamily.diagonal_iff f).mpr

end
end WeakUnits.Theta.Bisimplex.Total.Families
