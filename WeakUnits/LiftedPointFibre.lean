module
public import WeakUnits.CartesianDiagonalFibration

@[expose] public section

/-! # At a vertex the space of lifts is the strict fibre -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

def liftedPoint (p : Map E S) (z : S.obj 0) :
    SimpIso (stalk (project p) z) (Arc.fibre p z).toSimp where
  to :=
    { app := fun {m} t => ⟨(atZero E).inv.app t.val.right,
        (congrArg (fun r : ((box S).obj 0).obj m => r.app (Arrow.drop m,Arrow.ident m))
          t.val.agree.symm).trans
          (congrArg (S.act (Arrow.drop _)) t.property)⟩
      natural := fun u t => Subtype.ext ((atZero E).inv.natural u t.val.right) }
  inv :=
    { app := fun t => ⟨⟨z,(atZero E).to.app t.val,by
        apply Map.ext
        intro m v
        have e : v.1 = Arrow.drop m := Arrow.ext fun a h => Nat.eq_zero_of_le_zero (v.1.bound a h)
        exact (congrArg (fun v => S.act v z) e).trans
          (((S.constant_natural z v.2).symm.trans (congrArg (S.act v.2) t.property.symm)).trans
          (p.natural v.2 t.val).symm)⟩,rfl⟩
      natural := fun u t => Subtype.ext (Pair.ext rfl ((atZero E).to.natural u t.val)) }
  left t := Subtype.ext (Pair.ext t.property.symm ((atZero E).right t.val.right))
  right t := Subtype.ext ((atZero E).left t.val)

def fixedPoint (q : Transform X (base S)) (z : S.obj 0) :
    SimpIso (stalk q z) ((Constant.fixed q z).obj 0) where
  to :=
    { app := fun t => ⟨t.val,t.property.trans (S.constant_zero z).symm⟩
      natural := fun _ _ => rfl }
  inv :=
    { app := fun t => ⟨t.val,t.property.trans (S.constant_zero z)⟩
      natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

def atStalk {q : Transform X (base S)} {r : Transform Y (base S)}
    (f : Transform X Y) (e : f.thenMap r = q) (x : S.obj n) : Map (stalk q x) (stalk r x) :=
  Over.map _ _ (f := f.val n) (g := identity _) (fun t => SmallObject.apply_eq e t) rfl

end Total
end
end WeakUnits.Theta.Bisimplex
