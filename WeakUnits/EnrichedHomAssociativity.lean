module
public import WeakUnits.EnrichedQuasiUnits

@[expose] public section

/-! # Associativity on generalized points of the realized input homs -/
namespace WeakUnits.Cells.Native.Enrichment.Actions
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Cells.Native.Globular (Model Arrow)
open Cells.Native.Globular.Products (binary first second pair)
open Realization (send Pointwise)
open RealizedProduct (Same Inverse together)
open Tower.Tensor
noncomputable section
variable {n : Nat} {X Y : Model n}
variable {O : Type} {H : O → O → Model n} (D : Operation H) {x y z w : O}
variable {K : Pre (theta n)}

def product (a : Transform K (valueAt (H x y))) (b : Transform K (valueAt (H y z))) :=
  (a.pair b).thenMap (multiply D x y z)

theorem substitute {C : Theta.Cat} {K X Y Z X' Y' Z' : Pre C} (a : Transform K X)
    (b : Transform K Y) (i : Transform X X') (j : Transform Y Y') (k : Transform Z Z')
    (m : Transform (X.prod Y) Z) (m' : Transform (X'.prod Y') Z')
    (s : Same (m.thenMap k) ((together i j).thenMap m')) :
    Same (((a.pair b).thenMap m).thenMap k)
      (((a.thenMap i).pair (b.thenMap j)).thenMap m') :=
  s.pre (a.pair b)

theorem product_square (a : Transform K (valueAt (H x y))) (b : Transform K (valueAt (H y z))) :
    Same ((product D a b).thenMap (intoHom D x z))
      (((a.thenMap (intoHom D x y)).pair (b.thenMap (intoHom D y z))).thenMap
        (Coherent.multiply (system D) x y z)) :=
  substitute a b (intoHom D x y) (intoHom D y z) (intoHom D x z) (multiply D x y z)
    (Coherent.multiply (system D) x y z) (intertwines D x y z)

theorem cancel {C : Theta.Cat} {X Y Z : Pre C} (g : Transform Y Z)
    (e : Inverse g) {p q : Transform X Y} (h : Same (p.thenMap g) (q.thenMap g)) : Same p q :=
  let j : Same (g.thenMap e.map) (Transform.id _) := e.left
  (j.pre p).symm.trans ((h.post e.map).trans (j.pre q))

theorem at_triple {C : Theta.Cat} {K P Q R L M N : Pre C}
    (a : Transform K P) (b : Transform K Q) (c : Transform K R)
    (m : Transform (P.prod Q) L) (r : Transform (Q.prod R) M)
    (s : Transform (L.prod R) N) (t : Transform (P.prod M) N)
    (h : let T := P.prod Q
         let e := T.fst R
         Same (((e.thenMap m).pair (T.snd R)).thenMap s)
           (((e.thenMap (P.fst Q)).pair
            (((e.thenMap (P.snd Q)).pair (T.snd R)).thenMap r)).thenMap t)) :
    Same ((((a.pair b).thenMap m).pair c).thenMap s)
      ((a.pair ((b.pair c).thenMap r)).thenMap t) :=
  h.pre ((a.pair b).pair c)

theorem associative (a : Transform K (valueAt (H x y))) (b : Transform K (valueAt (H y z)))
    (c : Transform K (valueAt (H z w))) :
    Same (product D (product D a b) c) (product D a (product D b c)) := by
  apply cancel (intoHom D x w) (intoInverse D x w)
  refine (product_square D (product D a b) c).trans ?_
  refine (((product_square D a b).fst (c.thenMap (intoHom D z w))).post
    (Coherent.multiply (system D) x z w)).trans ?_
  refine (at_triple (a.thenMap (intoHom D x y)) (b.thenMap (intoHom D y z))
    (c.thenMap (intoHom D z w)) (Coherent.multiply (system D) x y z)
    (Coherent.multiply (system D) y z w) (Coherent.multiply (system D) x z w)
    (Coherent.multiply (system D) x y w)
    (Coherent.associative (system D) (admissible D) x y z w)).trans ?_
  exact (((product_square D b c).symm.snd (a.thenMap (intoHom D x y))).post
    (Coherent.multiply (system D) x y w)).trans (product_square D a (product D b c)).symm

end
end WeakUnits.Cells.Native.Enrichment.Actions
