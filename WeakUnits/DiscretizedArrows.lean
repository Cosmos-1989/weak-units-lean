module
public import WeakUnits.HomInclusions

@[expose] public section

/-! # Iterated hom maps induced by the original morphism of multisimplicial sets -/

namespace WeakUnits.Tamsamani.Fibres
open Transfer Coordinates
open Recursive.Essential (Obj)
open Theta (Pre Transform)
open Theta.Positive.Rect renaming product → grid
open Theta.Positive.Rect.Direct (Pair hom models)
open Theta.Direct.Grid.Fibres (Boxes)
noncomputable section
variable {m n k : Nat} {U V : Pre (grid n)} {X Y : Space.{0} n}

/-- The induced arrow is obtained by restricting the same morphism
at each pair. Endpoint equality only changes the target index. -/
inductive OverMap (f : Hom X Y) : {m : Nat} → {Z W : Space.{0} m} →
    Homs X m Z → Homs Y m W → Hom Z W → Prop
  | root : OverMap f .root .root f
  | step {m : Nat} {A B : Space.{0} (m+1)}
      {h : Homs X (m+1) A} {i : Homs Y (m+1) B} {g : Hom A B}
      (v : OverMap f h i g) {a : Tuple A 1} {b : Tuple B 1}
      (e : (fun j => g.app (a j)) = b) :
      OverMap f (.step h a) (.step i b) (through g e)

variable {Z W : Space.{0} m} {h : Homs X m Z} {i : Homs Y m W} {f : Hom X Y}
  {g : Hom Z W}

theorem OverMap.shape (v : OverMap f h i g) (t : Shape m) :
    h.shape t = i.shape t := by
  induction v with
  | root => rfl
  | step _ _ ih => exact ih (cons 1 t)

def reindex (X : Space n) {t s : Shape n} (e : t = s) (x : X.pt t k) : X.pt s k :=
  e ▸ x

theorem OverMap.inherited (v : OverMap f h i g) (t : Shape m) (x : Z.pt t k) :
    reindex Y (v.shape t) (f.app (h.incl t x)) = i.incl t (g.app x) := by
  induction v with
  | root => rfl
  | @step d _ _ u w r v a b e ih =>
    exact (ih (cons 1 t) x.val).trans
      (congrArg (w.incl (cons 1 t)) (through_val r e x).symm)

theorem Homs.tamsamani (h : Homs X m Z) (t : Recursive.Essential.T X) :
    Recursive.Essential.T Z := by
  induction h with
  | root => exact t
  | step _ a ih => exact Recursive.Essential.fibre_T ih a

theorem Homs.tuples (h : Homs X m Z) (t : Recursive.Essential.Tuples X) :
    Recursive.Essential.Tuples Z :=
  (Recursive.Essential.tuples_iff Z).mpr
    (h.tamsamani ((Recursive.Essential.tuples_iff X).mp t))

end
end WeakUnits.Tamsamani.Fibres
