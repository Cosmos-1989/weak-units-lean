module
public import WeakUnits.CategoryOfLabelledSystems

@[expose] public section

/-! # Regrouping the fibres over all labels recovers the total rows -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}
namespace Labels
variable {X Y Z : Pre C}
open Labels.System (faithful induced_identity induced_comp induced_iff)
variable {M N R : IndexedFamily B LocallyConstant}

def split (M : IndexedFamily B LocallyConstant) : System B :=
  ⟨M.parameter,unpack M,unpack_good M⟩

def splitMap (f : M.Hom N) : (split M).Hom (split N) :=
  ⟨f.base,natural f⟩

def projectRow (M : IndexedFamily B LocallyConstant) (i : C.Obj) :
    Transform ((split M).family.rows.obj i) (M.rows.obj i) where
  val := assemble (M.proj i)
  natural u t := M.rows.one (((M.rows.obj i).act u).app t.2.val)

theorem project_injective (M : IndexedFamily B LocallyConstant) (i : C.Obj) (m l : Nat) :
    Function.Injective (@((projectRow M i).val m).app l) := by
  rintro ⟨x,t,h⟩ ⟨y,s,g⟩ e
  change t = s at e
  cases e
  have d : x = y := h.symm.trans g
  subst y
  rfl

def forgetLabels (M : IndexedFamily B LocallyConstant) : (split M).family.Hom M where
  base := J.one M.parameter
  val := projectRow M
  natural {_ j} a := Transform.ext fun m _ t =>
    congrArg ((M.rows.res a).val m).app ((M.rows.obj j).ident t.2.val)
  over _ := Transform.ext fun _ _ t =>
    t.2.property.trans (SmallObject.apply_eq (B.one M.parameter) t.1).symm

theorem forget_weak (h : Rezk.Kan.MG.Ids J) (M : IndexedFamily B LocallyConstant) :
    IndexedFamily.Weak (forgetLabels M) := by
  refine ⟨h _,fun i n x => ?_⟩
  have e : (projectRow M i).thenMap (M.proj i) = (split M).family.proj i :=
    Transform.ext fun _ _ t => t.2.property
  exact (reindex_equiv (p := (M.proj i).val n) (SmallObject.apply_eq (B.one M.parameter) x)
    (f := (forgetLabels M).on i x) (g := atStalk _ e x) (fun _ => rfl)).mpr
      ((stalk_criterion _ e ((split M).family.good i).1 (M.good i).1 n).mp
        (assemble_equiv _ _) x)

end Labels
end
end WeakUnits.Theta.Bisimplex.Total.Families
