module
public import WeakUnits.ConstantCone
public import WeakUnits.IndexedSpaces

@[expose] public section

/-! # The category of elements of a covariant family and lifting strings -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

namespace Diagram

open Pasting.Families (pi)

structure Points (J : Category.{0,0}) where
  obj : J.Obj → Type
  act : ∀ {a b}, J.Hom a b → obj a → obj b
  one : ∀ {a} (v : obj a), act (J.one a) v = v
  mul : ∀ {a b c} (f : J.Hom a b) (g : J.Hom b c) (v : obj a),
    act (J.mul f g) v = act g (act f v)

namespace Points
variable (M : Points J)

def elements : Category.{0,0} where
  Obj := Σ x, M.obj x
  Hom u v := {f : J.Hom u.1 v.1 // M.act f u.2 = v.2}
  one u := ⟨_,M.one u.2⟩
  mul f g := ⟨_,(M.mul f.val g.val _).trans ((congrArg (M.act g.val) f.property).trans g.property)⟩
  left f := Subtype.ext (J.left f.val)
  right f := Subtype.ext (J.right f.val)
  assoc f g h := Subtype.ext (J.assoc f.val g.val h.val)

def forget : Fun M.elements J where
  obj u := u.1
  map f := f.val
  one _ := rfl
  mul _ _ := rfl

def track (p : String J n) (v : M.obj p.first) (i : Nat) (h : i ≤ n) :=
  M.act (p.hom 0 i (Nat.zero_le i) h) v

theorem along (p : String J n) (v : M.obj p.first) (i j : Nat) (a : i ≤ j) (b : j ≤ n) :
    M.act (p.hom i j a b) (M.track p v i (Nat.le_trans a b)) = M.track p v j b :=
  (M.mul _ _ _).symm.trans (congrArg (fun e => M.act e v) (p.comp 0 i j (Nat.zero_le _) a b))

def lift (p : String J n) (v : M.obj p.first) : String M.elements n where
  obj i h := ⟨_,M.track p v i h⟩
  hom i j a b := ⟨_,M.along p v i j a b⟩
  unit i h := Subtype.ext (p.unit i h)
  comp i j k a b c := Subtype.ext (p.comp i j k a b c)

theorem across {a b c d : M.elements.Obj} (u : a = c) (v : b = d)
    (f : M.elements.Hom a b) (g : M.elements.Hom c d) (e : HEq f.val g.val) : HEq f g := by
  subst c d
  exact heq_of_eq (Subtype.ext (eq_of_heq e))

theorem first (p : String J n) (v : M.obj p.first) : (M.lift p v).first.2 = v :=
  (congrArg (fun f => M.act f v) (p.unit 0 _)).trans (M.one v)

theorem recover (p : String M.elements n) :
    M.lift (p.post M.forget) p.first.2 = p := by
  have e : ∀ i h, (M.lift (p.post M.forget) p.first.2).obj i h = p.obj i h :=
    fun i h => Sigma.ext rfl (heq_of_eq (p.hom 0 i (Nat.zero_le _) h).property)
  exact String.ext e (fun _ _ _ _ => M.across (e _ _) (e _ _) _ _ HEq.rfl)

theorem lift_res (p : String J n) (v : M.obj p.first) (u : Arrow m n) :
    M.lift (p.res u) (M.act (p.front u) v) = (M.lift p v).res u := by
  have e : ∀ i h, (M.lift (p.res u) (M.act (p.front u) v)).obj i h =
      ((M.lift p v).res u).obj i h :=
    fun i h => Sigma.ext rfl (heq_of_eq (M.along p v _ _ (u.mono 0 i _ _ (Nat.zero_le _)) (u.bound i h)))
  exact String.ext e (fun _ _ _ _ => M.across (e _ _) (e _ _) _ _ HEq.rfl)


end Points

end Diagram
end WeakUnits.Bar
