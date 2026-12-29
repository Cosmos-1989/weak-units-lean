module
public import WeakUnits.CartesianFibresOverSets

@[expose] public section

/-! # A cartesian diagram over a simplex is objectwise equivalent to its terminal fibre -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

def shape (x : S.obj n) : Map (simplex n) S :=
  ⟨fun u => S.act u x,fun v u => (S.comp v u x).symm⟩

abbrev chart (q : Transform X (base S)) (x : S.obj n) :=
  pullback (baseMap (shape x)) q

def unpack (q : Transform X (base S)) (x : S.obj n) (m : Nat) :
    SimpIso (Families.sum fun u : Arrow m n => stalk q (S.act u x)) ((chart q x).obj m) where
  to :=
    { app := fun t => ⟨t.1,t.2.val,t.2.property.symm⟩
      natural := fun _ _ => rfl }
  inv :=
    { app := fun t => ⟨t.left,t.right,t.agree.symm⟩
      natural := fun _ _ => rfl }
  left _ := rfl
  right _ := rfl

def splitCopies (I : Type) (K : Simp) :
    SimpIso (times (Pasting.discrete I) K) (Families.sum (fun _ : I => K)) where
  to := ⟨fun t => ⟨t.1,t.2⟩,fun _ _ => rfl⟩
  inv := ⟨fun t => (t.1,t.2),fun _ _ => rfl⟩
  left _ := rfl
  right _ := rfl

abbrev panel (A K : Simp) := (base A).tensor K

def trivialize (q : Transform X (base S)) (x : S.obj n) :
    Transform (panel (simplex n) (stalk q x)) (chart q x) where
  val m := ((splitCopies (Arrow m n) (stalk q x)).to.thenMap
    (Families.add fun u : Arrow m n => restrict q u (x := x) rfl)).thenMap (unpack q x m).to
  natural u t := Pair.ext rfl (X.comp u t.1 t.2.val).symm

theorem trivialize_equiv {q : Transform X (base S)} (k : Injective q) (c : Cartesian q)
    (x : S.obj n) (m : Nat) : HEquiv ((trivialize q x).val m) :=
  ((HEquiv.of_iso (splitCopies (Arrow m n) (stalk q x))).comp
    (Families.add_equiv (fun u : Arrow m n => restriction_equiv c u (x := x) rfl)
      (fun _ => stalk_kan k x) (fun _ => stalk_kan k _))).comp (.of_iso (unpack q x m))

end Total
end
end WeakUnits.Theta.Bisimplex
