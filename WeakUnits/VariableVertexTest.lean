module
public import WeakUnits.RelativeIndexedSystems

@[expose] public section

/-! # Checking simplexwise equivalence on vertices under a change of base -/
namespace WeakUnits.Theta.Bisimplex.Total.Families
open Pasting
open Ordinary (Relative RelFun Zigzag DiagramInverses LocalizedInverses)
noncomputable section
variable {C : Cat} {J : Relative.{1,0}} {S T U : Simp} {i j k : C.Obj} {m n : Nat}
variable {B : Bases J C}

variable {X Y : Pre delta} {q : Transform X (base S)} {r : Transform Y (base T)}

theorem along_change (c : Local q) (d : Local r) (f : Transform X Y) (u : Map S T)
    (e : f.thenMap r = q.thenMap (baseMap u))
    (h : ∀ z : S.obj 0, HEquiv (onSimplex f u e z)) (x : S.obj n) :
    HEquiv (onSimplex f u e x) := by
  let v : Arrow 0 n := Arrow.pick 0
  apply HEquiv.cancel_right (d v (u.app x))
  apply (reindex_equiv (p := r.val 0) (u.natural v x).symm
    (g := (restrict q v (x := x) rfl).thenMap (onSimplex f u e (S.act v x)))
    (f := (onSimplex f u e x).thenMap (restrict r v (x := u.app x) rfl))
    (fun z => (f.natural v z.val).symm)).mpr
  exact (c v x).comp (h _)

theorem on_ready {M N : IndexedFamily B Ready} (f : M.Hom N) :
    IndexedFamily.Weak f ↔ J.weak f.base ∧
      ∀ i (x : ((B.obj M.parameter).obj i).obj 0), HEquiv (f.on i x) :=
  ⟨fun h => ⟨h.1,fun i => h.2 i 0⟩,fun h => ⟨h.1,fun i _ =>
    along_change (local_of_cartesian (M.good i).2) (local_of_cartesian (N.good i).2)
      _ _ (f.over i) (h.2 i)⟩⟩

theorem on_local {M N : IndexedFamily B LocallyConstant} (f : M.Hom N) :
    IndexedFamily.Weak f ↔ J.weak f.base ∧
      ∀ i (x : ((B.obj M.parameter).obj i).obj 0), HEquiv (f.on i x) :=
  ⟨fun h => ⟨h.1,fun i => h.2 i 0⟩,fun h => ⟨h.1,fun i _ =>
    along_change (M.good i).2 (N.good i).2 _ _ (f.over i) (h.2 i)⟩⟩

end
end WeakUnits.Theta.Bisimplex.Total.Families
