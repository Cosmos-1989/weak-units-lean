module
public import WeakUnits.ReadLabelledSystems

@[expose] public section

/-! # The unit is an isomorphism on all values and is natural for arbitrary parameter maps -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}
namespace Labels
variable {X Y Z : Pre C}

open Labels.System (faithful induced_identity induced_comp induced_iff)
variable {M N : System B}

def restore (M : System B) : M.Hom (split M.family) :=
  ⟨J.one M.parameter,(insert M.values).along (B.one M.parameter).symm⟩

theorem along_weak {D : Values X} {E : Values Y} {d d' : Transform X Y} (a : Natural d D E)
    (e : d = d') (w : ∀ x, HEquiv (a.val x)) : ∀ x, HEquiv ((a.along e).val x) := by
  cases e
  exact w

theorem restore_weak (h : Rezk.Kan.MG.Ids J) (M : System B) : System.Weak (restore M) :=
  ⟨h _,along_weak (insert M.values) (B.one M.parameter).symm
    (fun x => .of_iso (recover M.values x))⟩

theorem forget_restore (M : System B) (i : C.Obj) :
    ((restore M).induced.val i).thenMap (projectRow M.family i) = Transform.id _ := by
  apply Transform.ext
  intro m n t
  exact congrArg (fun f => ((projectRow M.family i).val m).app (Map.app f t))
    (apply_along (insert M.values) (B.one M.parameter).symm i m)

theorem restore_natural (f : M.Hom N) :
    System.comp f (restore N) = System.comp (restore M) (splitMap f.induced) := by
  apply faithful
  rw [induced_comp,induced_comp]
  apply IndexedFamily.Hom.ext ((J.right _).trans (J.left _).symm)
  intro i
  apply Transform.ext
  intro m n t
  apply project_injective N.family i m n
  exact (SmallObject.apply_eq (forget_restore N i) (((f.induced.val i).val m).app t)).trans
    (congrArg ((f.induced.val i).val m).app (SmallObject.apply_eq (forget_restore M i) t)).symm

def inclusion (B : Bases J C) (h : Rezk.Kan.MG.Ids J) :
    Ordinary.Change (.identity (labelled B)) ((collect B).follow (read B)) where
  val := restore
  weak := restore_weak h
  natural := restore_natural

end Labels
end
end WeakUnits.Theta.Bisimplex.Total.Families
