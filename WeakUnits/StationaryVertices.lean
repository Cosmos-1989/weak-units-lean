module
public import WeakUnits.RelativeEndpointPasting

@[expose] public section

/-! # An edge extension preserves every parameter on the object subspace -/
namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
open Ordinary (Relative RelFun)
noncomputable section
variable {C D : Relative.{1,0}} {X Y : Space.{1} 1} {m n k : Nat}
namespace Edges

variable {s : C.Obj → Object X} {V : Values C X s}
  {d : Fibrant X} {j : Hom (ordinary C) Y} {g : Hom Y X} {r : At (j.comp g) s}
  {p : agrees (fromMap (j.comp g) r) V}

theorem on_cylinder {I : Type 1} {u v : Hom (cylinder (Vertices.discrete I)) X}
    (b : ∀ a, u.app (p := obj) (k := 1) (Delta.ident 1,a) =
      v.app (p := obj) (k := 1) (Delta.ident 1,a)) : u = v := by
  apply Hom.ext
  rintro q k ⟨t,a⟩
  exact (u.nat (Op.drop q) t (Delta.ident 1,a)).trans
    ((congrArg (X.res (Op.drop q) t) (b a)).trans (v.nat (Op.drop q) t (Delta.ident 1,a)).symm)

theorem Extension.objects (E : Extension d j g r p) :
    (cyl ((Vertices.chain C).comp j)).comp E.H =
      (forget _).comp (((Vertices.chain C).comp j).comp g) := by
  apply on_cylinder
  intro a
  refine (E.stationary a).trans ?_
  rw [← r a]
  exact ((j.comp g).nat (op (Delta.ident 0)) (Delta.drop 1) (objectChain C a)).symm

theorem Extension.adjust (E : Extension d j g r p) (u : Hom (cylinder Y) X)
    (b : g = evaluate u 1) :
    ∃ w : Hom (cylinder Y) X, evaluate w 0 = evaluate u 0 ∧ evaluate w 1 = E.sent ∧
    (cyl ((Vertices.chain C).comp j)).comp w = (cyl ((Vertices.chain C).comp j)).comp u := by
  apply paste d (E.start.trans b)
  rw [← b]
  exact E.objects

end Edges
end
end WeakUnits.Rezk.Kan.MG
