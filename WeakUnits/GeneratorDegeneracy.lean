module
public import WeakUnits.LoweredGenerators

@[expose] public section

/-! # A split quotient sends a generating globe to a generator or to an identity -/
namespace WeakUnits.Theta.Dimension
open Site Collapse
open Collapse.Wreath Strings
open Pasting (Arrow)
noncomputable section
namespace Quotients
variable {n : Nat} {x y z w g : (theta n).Obj} {X Y : SetPre (theta n)}

theorem suspended_size (a : (theta n).Obj) :
    (Support.thetaSystem (n+1)).size (susp a) = (Support.thetaSystem n).size a + 1 := by
  change 1 + (0 + (Support.thetaSystem n).size a) = _
  omega

theorem collapse_test {a : X.obj x} (e : Lowered X a) {d : (theta n).hom x y}
    (hg : (Support.thetaSystem n).globe x) (hd : Split d)
    (s : (Support.thetaSystem n).size x = (Support.thetaSystem n).size y + 1) :
    ∃ b, X.res d b = a := by
  obtain ⟨w,p,b,u,v,r⟩ := decompose (S := Support.thetaSystem n) (X := X) a
  unfold Lowered at e
  rw [reduced u v r,s] at e
  obtain ⟨f,rfl⟩ := higher hd u hg (Nat.le_of_lt_succ e)
  exact ⟨X.res f b,(X.comp _ _ _).trans r⟩

theorem drop {d : (theta n).hom g x} (hd : Split d)
    (s : (Support.thetaSystem n).size x < (Support.thetaSystem n).size g) (b : X.obj x) :
    Lowered X (X.res d b) :=
  (lowered_iff _).mpr fun h => Nat.not_le_of_gt s (h d hd b rfl)

theorem constant_edge {C : Cat} {U V : Shape C} {a : C.Obj}
    (p : Hom U V) (i : Fin U.len) (h : Joint p.outer i) (f : C.hom a (U.slot i)) :
    mul (edge i f) p = mul ((wreath C).last (susp a))
      (Strings.vertex V _ (p.outer.bound i.val (Nat.le_of_lt i.isLt))) := by
  have e : (mul (edge i f) p).outer =
      (mul ((wreath C).last (susp a))
        (Strings.vertex V _ (p.outer.bound i.val (Nat.le_of_lt i.isLt)))).outer := by
    apply Arrow.ext
    intro j hj
    change j ≤ 1 at hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · rfl
    exact h.symm
  refine Hom.ext e ?_
  intro k l u v
  exact False.elim (Nat.not_le_of_gt v.2 v.1)

theorem disk_drop {x : (theta n).Obj} (hg : (Support.thetaSystem n).globe x)
    (pos : 0 < (Support.thetaSystem n).size x) :
    ∃ (y : (theta n).Obj) (d : (theta n).hom x y) (i : (theta n).hom y x),
      (Support.thetaSystem n).size x = (Support.thetaSystem n).size y + 1 ∧
      (Support.thetaSystem n).inert i ∧ (theta n).mul i d = (theta n).unit y := by
  induction n with
  | zero => exact False.elim (Nat.lt_irrefl 0 pos)
  | succ n ih =>
    rcases globe_cases x hg with rfl|⟨a,h,rfl⟩
    · exact False.elim (Nat.lt_irrefl 0 pos)
    by_cases k : 0 < (Support.thetaSystem n).size a
    · obtain ⟨b,d,i,r,u,e⟩ := ih h k
      refine ⟨susp b,up d,up i,?_,⟨fun _ _ => (Nat.zero_add _).symm,fun _ _ _ => u⟩,
        (up_mul i d).trans ((congrArg up e).trans (up_unit _))⟩
      rw [suspended_size,suspended_size,r]
    let C := theta (n+1)
    refine ⟨C.pt,C.last (susp a),source a,?_,vertex_inert _ _ _,
      (C.unique _).trans (C.unique _).symm⟩
    rw [suspended_size]
    change _ = 0+1
    omega

end Quotients
end
end WeakUnits.Theta.Dimension
