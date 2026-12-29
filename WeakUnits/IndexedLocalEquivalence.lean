module
public import WeakUnits.IndexedCover

@[expose] public section

/-! # Removing the lifting hypotheses from the target of the family comparison -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}
variable {P : Condition}
open Positive.Row (replace replace_equiv replace_natural fibrantMap fibrantModel replace_fibrant)

open IndexedFamily (forget resolve resolvedMap resolved_iff)

def forgetReady (B : Bases J C) : RelFun (systems B Ready) (systems B LocallyConstant) where
  obj := forget
  map f := ⟨f.base,f.val,f.natural,f.over⟩
  one _ := rfl
  mul _ _ := rfl
  weak _ h := h

def prepare (B : Bases J C) : RelFun (systems B LocallyConstant) (systems B Ready) where
  obj := resolve
  map := resolvedMap
  one _ := rfl
  mul _ _ := rfl
  weak f := (resolved_iff f).mpr

def toLoose (M : IndexedFamily B LocallyConstant) : M.Hom M.resolve.forget where
  base := J.one M.parameter
  val i := replace (M.rows.obj i)
  natural a := (replace_natural (M.rows.res a)).symm
  over i := (covers (M.proj i)).trans (Transform.ext fun _ _ x =>
    (SmallObject.apply_eq (B.one M.parameter) (((M.proj i).val _).app x)).symm)

def toReady (M : IndexedFamily B Ready) : M.Hom M.forget.resolve :=
  let u := toLoose M.forget
  ⟨u.base,u.val,u.natural,u.over⟩

theorem toLoose_weak (h : Rezk.Kan.MG.Ids J) (M : IndexedFamily B LocallyConstant) :
    IndexedFamily.Weak (toLoose M) := by
  refine ⟨h _,fun i n x => ?_⟩
  exact (reindex_equiv (p := (cover (M.proj i)).val n)
    (SmallObject.apply_eq (B.one M.parameter) x)
    (f := (toLoose M).on i x) (g := atStalk _ (covers (M.proj i)) x)
    (fun _ => rfl)).mpr (cover_at (M.proj i) (M.good i).1 x)

variable (B)

def looseUnit (h : Rezk.Kan.MG.Ids J) :
    Ordinary.Change (.identity (systems B LocallyConstant)) ((prepare B).follow (forgetReady B)) where
  val := toLoose
  weak := toLoose_weak h
  natural f := IndexedFamily.Hom.ext ((J.right f.base).trans (J.left f.base).symm)
    (fun i => (replace_natural (f.val i)).symm)

def readyUnit (h : Rezk.Kan.MG.Ids J) :
    Ordinary.Change (.identity (systems B Ready)) ((forgetReady B).follow (prepare B)) where
  val := toReady
  weak M := toLoose_weak h M.forget
  natural f := IndexedFamily.Hom.ext ((J.right f.base).trans (J.left f.base).symm)
    (fun i => (replace_natural (f.val i)).symm)

theorem forget_inverses (h : Rezk.Kan.MG.Ids J) :
    DiagramInverses (forgetReady B) (prepare B) :=
  ⟨fun _ u => (Zigzag.step (readyUnit B h)).pre u,.step (looseUnit B h)⟩

end
end WeakUnits.Theta.Bisimplex.Total.Families
