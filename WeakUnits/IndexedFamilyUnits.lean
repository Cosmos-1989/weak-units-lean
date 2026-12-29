module
public import WeakUnits.IndexedDiagonal

@[expose] public section

/-! # The unit and counit commute with the whole diagram and with changes of parameter -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}

def evaluation (M : Family B) : M.values.family.Hom M where
  base := J.one M.parameter
  val :=
    { val := fun i => eval (M.proj.val i)
      natural := fun f x => congrArg (fun p => Map.app p x) (eval_natural _ _ (M.square f)) }
  over := Transform.ext fun i _ x =>
    (congrArg (fun p => Map.app p x) (eval_over (M.proj.val i))).trans
      (SmallObject.apply_eq (B.one M.parameter) ((Total.project (M.proj.val i)).val _ |>.app x)).symm

def expansion (M : IndexedFamily B Ready) : M.Hom M.family.values where
  base := J.one M.parameter
  val i := unit (M.proj i)
  natural f := unit_natural _ _ (M.over f)
  over i := Transform.ext fun _ _ x =>
    (SmallObject.apply_eq (B.one M.parameter) (((M.proj i).val _).app x)).symm

theorem evaluation_weak (h : Rezk.Kan.MG.Ids J) (M : Family B) :
    Family.Weak (evaluation M) := by
  refine ⟨h _,fun i x => ?_⟩
  exact (reindex_equiv (p := M.proj.val i) (SmallObject.apply_eq (B.one M.parameter) x)
    (f := (evaluation M).atVertex i x)
    (g := onFibre (p := total (Total.project (M.proj.val i))) (r := M.proj.val i)
      (eval (M.proj.val i)) (identity _) (eval_over _) x) (fun _ => rfl)).mpr
      (eval_fibre _ (M.kan i) x)

theorem expansion_weak (h : Rezk.Kan.MG.Ids J) (M : IndexedFamily B Ready) :
    IndexedFamily.Weak (expansion M) := by
  apply (on_ready _).mpr
  refine ⟨h _,fun i x => ?_⟩
  exact (reindex_equiv (p := (M.family.values.proj i).val 0)
    (SmallObject.apply_eq (B.one M.parameter) x)
    (f := (expansion M).on i x) (g := atStalk _ (unit_over (M.proj i)) x)
    (fun _ => rfl)).mpr (unit_at_vertex (M.good i).1 (M.good i).2 x)

variable (B)

def counit (h : Rezk.Kan.MG.Ids J) :
    Ordinary.Change ((takeSections B).follow (takeDiagonal B)) (.identity (families B)) where
  val := evaluation
  weak := evaluation_weak h
  natural f := Family.Hom.ext ((J.right f.base).trans (J.left f.base).symm)
    (Transform.ext fun _ _ _ => rfl)

def unitTransformation (h : Rezk.Kan.MG.Ids J) :
    Ordinary.Change (.identity (systems B Ready)) ((takeDiagonal B).follow (takeSections B)) where
  val := expansion
  weak := expansion_weak h
  natural f := IndexedFamily.Hom.ext ((J.right f.base).trans (J.left f.base).symm)
    (fun i => unit_natural _ _ (f.over i))

theorem ready_inverses (h : Rezk.Kan.MG.Ids J) :
    DiagramInverses (takeSections B) (takeDiagonal B) :=
  ⟨fun _ u => (Zigzag.step (counit B h)).rev.pre u,.step (unitTransformation B h)⟩

end
end WeakUnits.Theta.Bisimplex.Total.Families
