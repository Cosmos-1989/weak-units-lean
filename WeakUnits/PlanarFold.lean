module
public import WeakUnits.PlanarFactors

@[expose] public section

/-! # Evaluation on a class of planar words closed under both products' factors -/
namespace WeakUnits.Cells.Plane
open Native
variable {O : Type} {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section


variable {G : U.Ends → Type} {R : Type}
    {x y z w t a b c u v : Tile G} {i : Fin 4}
open Expression

/-- A relation may specify the new value using auxiliary pieces.
    Its existence is needed only on the indicated class of terms. -/
structure PlanarFold (G : U.Ends → Type) (R : Type) where
  scope : Tile G → Prop
  restrict : ∀ {x y}, scope y → Subword x y → scope x
  valid : Tile G → R → Prop
  atom : ∀ {a}, G a → R
  initial : ∀ {a} (g : G a), scope (Tile.symbol g) → valid (Tile.symbol g) (atom g)
  step : Fin 4 → Tile G → Tile G → Tile G → R → R → R → Prop
  possible : ∀ {i x y z l r}, Product (free U.next G) i x y z → scope z →
    valid x l → valid y r → ∃ s, valid z s ∧ step i x y z l r s

namespace PlanarFold
variable (F : PlanarFold G R)

structure Join (i : Fin 4) (x y z : Tile G) (l r s : R) : Prop where
  prod : Product (free U.next G) i x y z
  inside : F.scope z
  left : F.valid x l
  right : F.valid y r
  last : F.valid z s
  rule : F.step i x y z l r s

def Associative (i : Fin 4) : Prop :=
  ∀ ⦃x y z a b t l m n j k r s⦄, F.Join i x y a l m j → F.Join i a z t j n r →
    F.Join i y z b m n k → F.Join i x b t l k s → r = s

def Interchange : Prop :=
  ∀ ⦃x y z w a b c t v l m n o p q r s u f⦄, F.Join 1 x y a l m p → F.Join 1 z w b n o q →
    F.Join 0 a b v p q u → F.Join 0 x z c l n r → F.Join 0 y w t m o s → F.Join 1 c t v r s f → u = f

structure Coherent : Prop where
  horizontal : F.Associative 0
  vertical : F.Associative 1
  interchange : F.Interchange

open Classical in
def combine (i : Fin 4) (x y z : Tile G) (l r : R) : R :=
  if h : ∃ s, F.valid z s ∧ F.step i x y z l r s then h.choose else l

theorem joins {l r : R} (p : Product (free U.next G) i x y z) (h : F.scope z)
    (u : F.valid x l) (v : F.valid y r) :
    F.Join i x y z l r (F.combine i x y z l r) := by
  have e := F.possible p h u v
  rw [combine,dite_eq_left e]
  exact ⟨p,h,u,v,e.choose_spec.1,e.choose_spec.2⟩

def raw : ∀ {a}, Term U.next G a → R
  | _,.gen g => F.atom g
  | _,.mul (i := i) p x y =>
    F.combine i (pack x) (pack y) (pack (.mul p x y)) (raw x) (raw y)

theorem sound {a} (x : Term U.next G a) (h : F.scope (pack x)) : F.valid (pack x) (F.raw x) := by
  induction x with
  | gen g => exact F.initial g h
  | mul p x y u v =>
    have d := Expression.join p x y
    exact (F.joins d h (u (F.restrict h (.left d))) (v (F.restrict h (.right d)))).last

theorem raw_join {a b c} (p : U.next.P i a b c) (x : Term U.next G a) (y : Term U.next G b)
    (h : F.scope (pack (.mul p x y))) :
    F.Join i (pack x) (pack y) (pack (.mul p x y)) (F.raw x) (F.raw y) (F.raw (.mul p x y)) := by
  have d := Expression.join p x y
  exact F.joins d h (F.sound x (F.restrict h (.left d))) (F.sound y (F.restrict h (.right d)))

end PlanarFold

end
end WeakUnits.Cells.Plane
