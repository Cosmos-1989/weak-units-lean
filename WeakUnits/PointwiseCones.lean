module
public import WeakUnits.CovariantPoints

@[expose] public section

/-! # Cones of products indexed by varying sets of vertices -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

namespace Diagram

open Pasting.Families (pi)

namespace Points
variable (M : Points J)

def constant (J : Category.{0,0}) (X : Simp) : Diagram J where
  obj _ := X
  res _ := identity _
  unit _ := rfl
  comp _ _ _ := rfl

def power (X : Simp) : Diagram J where
  obj j := pi (fun _ : M.obj j => X)
  res f := ⟨fun t v => t (M.act f v),fun _ _ => rfl⟩
  unit t := funext fun v => congrArg t (M.one v)
  comp f g t := funext fun v => congrArg t (M.mul f g v).symm

def split (X : Simp) : SimpIso (M.power X).limit (constant M.elements X).limit where
  to :=
    { app := fun t =>
        { val := fun p u => t.val (p.post M.forget) u p.first.2
          natural := fun v p u => (congrFun (t.natural v (p.post M.forget) u) p.first.2).trans
            (congrArg (t.val ((p.res v).post M.forget) (v.comp u)) (p.front v).property) }
      natural := fun _ _ => rfl }
  inv :=
    { app := fun t =>
        { val := fun p u v => t.val (M.lift p v) u
          natural := fun w p u => funext fun v =>
            (t.natural w (M.lift p v) u).trans
              (congrArg (fun z => (show X.obj _ from t.val z (w.comp u))) (M.lift_res p v w).symm) }
      natural := fun _ _ => rfl }
  left t := Cone.ext fun p u => funext fun v => congrArg (t.val p u) (M.first p v)
  right t := Cone.ext fun p u => congrArg (fun z => (show X.obj _ from t.val z u)) (M.recover p)

def look (X : Simp) (j : J.Obj) (v : M.obj j) : Map (M.power X).limit X :=
  ((M.power X).eval j).thenMap (Families.atCoord _ v)

theorem evaluation {G : Fun M.elements M.elements} (j : J.Obj) (v : M.obj j)
    (a : Change (ident M.elements) G) (b : Change (Diagram.constant M.elements ⟨j,v⟩) G)
    (k : KanObject X) : HEquiv (M.look X j v) := by
  have h : HEquiv (identity X) := ⟨identity _,.refl _,.refl _⟩
  have e : (M.split X).to.thenMap ((constant M.elements X).eval ⟨j,v⟩) = M.look X j v := by
    apply Map.ext
    intro n t
    rfl
  rw [← e]
  exact (HEquiv.of_iso (M.split X)).comp
    (Deform.diagram_equiv (constant M.elements X) ⟨j,v⟩ a b (fun _ => k) (fun _ => h) (fun _ => h))


end Points

end Diagram
end WeakUnits.Bar
