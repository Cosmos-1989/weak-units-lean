module
public import WeakUnits.RowEndpointInclusion

@[expose] public section

/-! # An edge with fixed endpoints factors uniquely through its inner marked space -/
namespace WeakUnits.Cells.Native.ModelFor.Endpoints
open Theta Theta.Site Theta.Strings Theta.Positive
open Cells.Native.Globular (Model Arrow)
open ModelFor.Horizontal (root face marks atLevel alongFace)
open ModelFor.Spine (zero Leg vertexAt)
open Unital.Blocks (pick)
open Disks (globes)
noncomputable section
variable {n : Nat} {A : Layer (initial (n+1))} {W : Tower (n+1) A.next n} {h : 0 < n+1}
    (r : (Tower.step h A W).Recursive)
    {x y z : A.X PUnit.unit} {s t : (theta n).Obj}
    {P : Space (site n)} {D : Marking (globes n) P}
variable (u : Leg D (root r) 1)
    (a₀ : u.seq (face (root r) (pick (0 : Fin 2))) = constant r x)
    (a₁ : u.seq (face (root r) (pick (1 : Fin 2))) = constant r y)
include a₀ a₁ in
theorem as_bead {k} (v : (P.obj t).obj k) : ∃ p : (W.system.atShape t).X (bd x y),
    String.bead (N := W.system) p = (u.map.val t).app v :=
  Spine.bead_for r (t := t) _ (Spine.leg_eq (pick (0 : Fin 2)) a₀ v)
    (Spine.leg_eq (pick (1 : Fin 2)) a₁ v)

def lift : Marking.Hom D (W.marks (bd x y)) where
  map := {
    val := fun t => ⟨fun v => (as_bead r u a₀ a₁ v).choose,by
      intro i j g v
      apply Decoding.bead_one (N := W.system)
      exact (as_bead r u a₀ a₁ _).choose_spec.trans
        (((u.map.val t).natural g v).trans (as_bead r u a₀ a₁ v).choose_spec.symm)⟩
    natural := by
      intro s t k g p v
      apply Decoding.bead_one (N := W.system)
      refine (as_bead r u a₀ a₁ _).choose_spec.trans ((u.map.natural g p v).trans ?_)
      have e := (as_bead r u a₀ a₁ v).choose_spec
      exact (congrArg (((Row.horizontal ((root r).val.nerve PUnit.unit) 1).act g p).app
        (m := k)) e.symm).trans (String.up h _ g p) }
  keep k t w := by
    apply (marked r k _).mp
    exact (congrArg ((marks (root r) 1).has k) (as_bead r u a₀ a₁ t).choose_spec).mpr
      (u.keep _ _ w)

include a₀ a₁ in
theorem incl_lift : includeEdge r (lift r u a₀ a₁) = u :=
  Marking.Hom.ext (Mor.ext fun _ _ v => (as_bead r u a₀ a₁ v).choose_spec)

theorem incl_inj {a b : Marking.Hom D (W.marks (bd x y))}
    (e : includeEdge r a = includeEdge r b) : a = b :=
  Marking.Hom.ext (Mor.ext fun t k v =>
    Decoding.bead_one (N := W.system) (congrArg (fun f : Leg D (root r) 1 =>
      (f.map.val t).app (m := k) v) e))

end
end WeakUnits.Cells.Native.ModelFor.Endpoints
