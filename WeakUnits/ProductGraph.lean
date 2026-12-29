module
public import WeakUnits.StrictTowerFunctors

@[expose] public section

/-! # Componentwise enriched composition on a product -/
namespace WeakUnits.StrictTower
open Ordinary (Category)
noncomputable section
variable {V : Cartesian} {A B C D : Enriched V} {T S : V.Obj}

abbrev productGraph (A B : Enriched V) : Graph V where
  Obj := A.Obj × B.Obj
  hom x y := V.pair (A.hom x.1 y.1) (B.hom x.2 y.2)
  unit x := V.join (A.unit x.1) (B.unit x.2)
  compose _ _ _ :=
    V.join (A.mul (V.mul (V.fst _ _) (V.fst _ _)) (V.mul (V.snd _ _) (V.fst _ _)))
      (B.mul (V.mul (V.fst _ _) (V.snd _ _)) (V.mul (V.snd _ _) (V.snd _ _)))

namespace ProductGraph
variable {x y z : (productGraph A B).Obj}

def first (f : V.Hom T ((productGraph A B).hom x y)) :
    V.Hom T (A.hom x.1 y.1) := V.mul f (V.fst _ _)
def second (f : V.Hom T ((productGraph A B).hom x y)) :
    V.Hom T (B.hom x.2 y.2) := V.mul f (V.snd _ _)

theorem first_id (T : V.Obj) (x : (productGraph A B).Obj) :
    first ((productGraph A B).identity T x) = A.identity T x.1 := by
  unfold first Graph.identity
  rw [V.assoc]; exact congrArg (V.mul (V.bang T)) (V.first _ _)

theorem second_id (T : V.Obj) (x : (productGraph A B).Obj) :
    second ((productGraph A B).identity T x) = B.identity T x.2 := by
  unfold second Graph.identity
  rw [V.assoc]; exact congrArg (V.mul (V.bang T)) (V.second _ _)

theorem first_mul (f : V.Hom T ((productGraph A B).hom x y))
    (g : V.Hom T ((productGraph A B).hom y z)) :
    first ((productGraph A B).mul f g) = A.mul (first f) (first g) := by
  unfold first Graph.mul productGraph
  dsimp only
  rw [V.assoc, V.first, A.pre_mul, ← V.assoc, V.first, ← V.assoc, V.second]
  rfl

theorem second_mul (f : V.Hom T ((productGraph A B).hom x y))
    (g : V.Hom T ((productGraph A B).hom y z)) :
    second ((productGraph A B).mul f g) = B.mul (second f) (second g) := by
  unfold second Graph.mul productGraph
  dsimp only
  rw [V.assoc, V.second, B.pre_mul, ← V.assoc, V.first, ← V.assoc, V.second]
  rfl

theorem ext {f g : V.Hom T ((productGraph A B).hom x y)}
    (p : first f = first g) (q : second f = second g) : f = g := V.detect p q

end ProductGraph

open ProductGraph

abbrev product (A B : Enriched V) : Enriched V where
  toGraph := productGraph A B
  left f := ext (by rw [first_mul, first_id, A.left]) (by rw [second_mul, second_id, B.left])
  right f := ext (by rw [first_mul, first_id, A.right]) (by rw [second_mul, second_id, B.right])
  assoc f g h := ext (by simp only [first_mul, A.assoc]) (by simp only [second_mul, B.assoc])

end
end WeakUnits.StrictTower
