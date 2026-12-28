module
public import WeakUnits.RepresentableLabel

@[expose] public section

/-! # A unique wreath map with the prescribed core restrictions -/

namespace WeakUnits.Theta.Strings.Representable
open Site Collapse.Wreath
open Pasting (Arrow)
noncomputable section
variable {C D : Cat} {S : Support C} {F : Fun C D} {X : Shape C} {Y : Shape D}
  {x y : C.Obj}

open Support.Wreath (inner_eq)

variable (p : Data S F X Y) (c : ConstantOn S) (k : Local S F Y)

theorem fits : p.Fits (assemble p c k) := by
  constructor
  · intro i hi
    change mul (F.onHom (vertex X i hi)) (assemble p c k) =
      (show Hom (F.onShape (pt C)) Y from p.obj i hi)
    refine Hom.ext (Arrow.ext ?_) (fun j => Fin.elim0 j)
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rfl
  intro x i g h
  change mul (F.onHom (edge (X := X) i g)) (assemble p c k) = col p i g h
  refine Hom.ext (Arrow.ext ?_) ?_
  · intro u hu
    change u ≤ 1 at hu
    have m : u = 0 ∨ u = 1 := by omega
    rcases m with rfl|rfl
    · exact (start p i g h).symm
    exact (finish p i g h).symm
  intro u j a b
  obtain rfl : u = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have t : Cross (axis p c) i j := a
  exact (component (F.onHom (edge (X := X) i g)) (assemble p c k) _ i j
    (hit_edge (X := X) i g) t a).trans (restrict_inner p c i j t k g h)

theorem unique (u : Hom (F.onShape X) Y) (m : p.Fits u) :
    u = assemble p c k := by
  refine Hom.ext (Arrow.ext ?_) ?_
  · intro i hi
    exact congrArg (fun v : Hom (F.onShape (pt C)) Y => v.outer.first) (m.obj i hi)
  intro i j a b
  let t : (lower F Y j).obj (X.slot i) := u.inner i j a
  have e : sections (lower F Y j) (S.core (X.slot i)) t = innerLabel p c i j b := by
    apply Label.ext
    intro x g h
    have r : mul (F.onHom (edge (X := X) i g)) u = col p i g h := m.col i g h
    have s : Cross (F.onHom (edge (X := X) i g)).outer (0 : Fin 1) i := hit_edge (X := X) i g
    exact (component (F.onHom (edge (X := X) i g)) u _ i j s a (compose_cross s a)).symm.trans
      (inner_eq r _ _ _ (hits p c i j g h b))
  have eq := (k j (X.slot i)).one (yoneda _ t).label (chosen p c i j k b)
    (e.trans ((k j (X.slot i)).onto (innerLabel p c i j b)).choose_spec.symm)
  exact (Label.point_yo t).symm.trans (congrArg Label.point eq)

theorem strict (c : ConstantOn S) (k : Local S F Y) :
    StrictSegal (Support.wreathSystem S) (model F Y) :=
  (Chart.globes S).mpr fun _ p => ⟨assemble p c k,fits p c k,unique p c k⟩

end
end WeakUnits.Theta.Strings.Representable
