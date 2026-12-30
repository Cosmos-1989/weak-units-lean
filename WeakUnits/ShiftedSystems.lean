module
public import WeakUnits.DirectionShift
public import WeakUnits.EnrichedFibrancy

@[expose] public section

/-! # Fibrewise isomorphisms of positive systems with shifted products -/
namespace WeakUnits.Cells.Native.Shift
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
variable {B C : Type} {n d e w v : Nat} {S : Signature B d w} {T : Signature C e v}
    {f : Shift S T} {J : Theta.Cat} {W : Wide J} {a b c : B} {x y : J.Obj}
structure Compare (f : Shift S T) (N : System S W) (M : System T W) where
  to : ∀ x a, (N.atShape x).X a → (M.atShape x).X (f.wall a)
  inv : ∀ x a, (M.atShape x).X (f.wall a) → (N.atShape x).X a
  left : ∀ x a r, inv x a (to x a r) = r
  right : ∀ x a r, to x a (inv x a r) = r
  natural : ∀ {x y a} (g : J.hom x y) (k : W.has g) (r : (N.atShape y).X a),
    to x a ((N.pull g k).val a r) = (M.pull g k).val (f.wall a) (to y a r)
  mult : ∀ {x i a b c} (p : S.P i a b c) (r : (N.atShape x).X a) (s : (N.atShape x).X b),
    to x c ((N.atShape x).op p r s) = (M.atShape x).op (f.joint p) (to x a r) (to x b s)

namespace Compare
variable {N : System S W} {M : System T W} (q : Compare f N M)

theorem inj {r s : (N.atShape x).X a} (h : q.to x a r = q.to x a s) : r = s :=
  (q.left _ _ _).symm.trans ((congrArg (q.inv x a) h).trans (q.left _ _ _))

def forward (a : B) : Mor (N.space a) (M.space (f.wall a)) where
  val x := ⟨q.to x a,fun _ _ => rfl⟩
  natural g k r := q.natural g k r

def reverse (a : B) : Mor (M.space (f.wall a)) (N.space a) where
  val x := ⟨q.inv x a,fun _ _ => rfl⟩
  natural := by
    intro x y k g h r
    apply q.inj
    exact (q.right x a _).trans ((q.natural g h (q.inv y a r)).trans
      (congrArg ((M.pull g h).val _) (q.right y a r))).symm

theorem forward_reverse (a : B) : (q.forward a).seq (q.reverse a) = (N.space a).id :=
  Mor.ext fun _ _ _ => q.left _ _ _

theorem reverse_forward (a : B) : (q.reverse a).seq (q.forward a) = (M.space (f.wall a)).id :=
  Mor.ext fun _ _ _ => q.right _ _ _

end Compare

end
end WeakUnits.Cells.Native.Shift
