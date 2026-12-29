module
public import WeakUnits.AssembleSimplexFibres

@[expose] public section

/-! # Recovery of a cartesian family from the diagonal fibration -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

variable {q : Transform X (base S)}

theorem unit_at_vertex (k : Injective q) (c : Cartesian q) (z : S.obj 0) :
    HEquiv (atStalk (unit q) (unit_over q) z) := by
  have w : (atStalk (unit q) (unit_over q) z).thenMap (liftedPoint (total q) z).to =
      (fixedPoint q z).to.thenMap (Constant.embed (Constant.fixed q z)) :=
    Map.ext fun t => Subtype.ext ((X.obj _).ident _)
  refine HEquiv.cancel_right (.of_iso (liftedPoint (total q) z)) ?_
  rw [w]
  exact (HEquiv.of_iso (fixedPoint q z)).comp
    (Constant.on_fixed k (total_fibration k c) (fun m => c m 0) z)

theorem unit_equiv (k : Injective q) (c : Cartesian q) (m : Nat) :
    HEquiv ((unit q).val m) :=
  (vertex_criterion (unit q) (unit_over q) k (project_injective (total_fibration k c))
    c (project_cartesian (total_fibration k c))).mpr (unit_at_vertex k c) m

theorem triangle (q : Transform X (base S)) :
    (diagMap (unit q)).thenMap (eval (total q)) = identity (diag X) :=
  take_give (X := X) (identity _)

theorem other_triangle (p : Map E S) :
    ((unit (project p)).thenMap (value (total (project p)))).thenMap (boxMap (eval p)) =
      value p := give_take (value p)

end Total
end
end WeakUnits.Theta.Bisimplex
