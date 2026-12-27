module
public import WeakUnits.DoubledSpine

@[expose] public section

/-! # Descent of a spine when one edge is strictly degenerate -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Repeat
variable (i : Fin (m+1))

def liftFace (a : (spine m).obj.pt p k) :=
  (lift_short i (a := a.val) a.property).choose

theorem face (a : (spine m).obj.pt p k) : Short (liftFace i a) ∧ (liftFace i a).comp (dup i) = a.val :=
  (lift_short i (a := a.val) a.property).choose_spec

variable (f : Hom T (layer Z (m+1)))
    (v : ∀ {k} (x : T.pt () k), StrictAt i (f.app x))

def descend (v : ∀ {k} (x : T.pt () k), StrictAt i (f.app x)) :
    Hom (prod (spine m).obj (vert 1 T)) Z where
  app x := (act Z (liftFace i x.1)).app (f.app x.2)
  nat := by
    intro p q k l b s x
    refine Eq.trans ?_ ((Rows.realize f).nat b s (liftFace i x.1,x.2))
    apply consistent i (face i _).1 (b := b.1.comp (liftFace i x.1)) _ _ (v _)
    · exact fun j k => (face i x.1).1 (b.1.app j) (b.1.app k)
    exact (face i _).2.trans (congrArg (Delta.comp b.1) (face i x.1).2.symm)

include v

theorem old {a : Delta n (m+1)} (h : Short a) (t : T.pt () k) :
    (descend i f v).app (p := key n) (⟨a.comp (dup i),short_dup i h⟩,t) =
      (act Z a).app (f.app t) :=
  consistent i (face i _).1 h (face i _).2 (v t)

theorem match_spine (u : Hom T (layer Z m))
    (e : (prodMap (incl (spine m)) (Hom.id (vert 1 T))).comp (Rows.realize u) = descend i f v) :
    (prodMap (incl (spine (m+1))) (Hom.id (vert 1 T))).comp
      (Rows.realize (u.comp (act Z (dup i)))) =
    (prodMap (incl (spine (m+1))) (Hom.id (vert 1 T))).comp (Rows.realize f) := by
  apply Hom.ext
  intro p k x
  exact (Rows.act_comp Z x.1.val (dup i) (u.app x.2)).trans
    ((app_eq e (p := p) (⟨_,short_dup i (a := x.1.val) x.1.property⟩,x.2)).trans
      (old i f v (a := x.1.val) x.1.property x.2))

end Repeat

end MG

end
end WeakUnits.Rezk.Kan
