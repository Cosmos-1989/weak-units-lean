module
public import WeakUnits.SumRealization

@[expose] public section

/-! # Paths with fixed boundaries in a coproduct stay in one summand -/
namespace WeakUnits.Cells.Native.Union.Real
open Theta Theta.Site Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Disks (globes)
open Recognition (Fixed side)
noncomputable section
variable {n : Nat} {I : Type} (F : I → Model n)
theorem motion {J : Theta.Cat} {x y : J.Obj} {P : I → Pre J}
    (f : Bool → J.hom x y) (g : J.hom y x) (i : I)
    (u : ((P i).obj x).obj 0) (v : ((P i).obj y).obj 0)
    (h : Twin.Motion (Assembly.fullSum P) f g ⟨i,u⟩ ⟨i,v⟩) :
    Twin.Motion (P i) f g u v := by
  obtain ⟨⟨j,t⟩,a,b,e⟩ := h
  have eq : j = i := congrArg (fun s : Σ k, ((P k).obj y).obj 0 => s.1) a
  subst j
  refine ⟨t,?_,?_,?_⟩
  · exact eq_of_heq (Sigma.mk.inj a).2
  · exact eq_of_heq (Sigma.mk.inj b).2
  · intro k
    exact eq_of_heq (Sigma.mk.inj (e k)).2

theorem same_name (i : I) (t : (theta n).Obj)
    (x : Raw.Shapes t (terms F i)) :
    (((label F PUnit.unit).val t).app (m := 0) (Raw.combine (terms F) t ⟨i,x⟩)) =
      (⟨i,((((terms F i).label PUnit.unit).val t).app (m := 0) x)⟩ :
        Σ j, ((part F j).obj t).obj 0) :=
  (congrArg (fun v : Mor (Raw.nerve (terms F i)) (restrict (site n) (target F)) =>
    (Mor.val v t).app (m := 0) x)
    ((square F i).commutes PUnit.unit)).symm

end
end WeakUnits.Cells.Native.Union.Real
