module
public import WeakUnits.ComponentRestrictions

@[expose] public section

/-! # Restricting a mapping space using a component-invariant test on vertices -/

namespace WeakUnits.Rezk.Kan.Select
open Tamsamani Transfer
noncomputable section
universe u v
variable {X : Space.{u} 0} {Y : Space.{v} 0} {k l : Nat}

structure Test (X : Space.{u} 0) where
  holds : X.pt () 0 → Prop
  invariant : ∀ {x y}, cls X x = cls X y → (holds x ↔ holds y)

variable (P : Test X) (Q : Test Y)

theorem class_res (s : Delta k l) (x : X.pt () l) :
    cls X (atVertex X 0 (X.res () s x)) = cls X (atVertex X 0 x) := by
  have e := vertex_res (X := X) (p := ()) () s 0 x
  exact (congrArg (cls X) (e.trans (X.ident _))).trans (same_class x _ 0)

def part : Part X where
  has x := P.holds (atVertex X 0 x)
  stable _ s x h := (P.invariant (class_res s x)).mpr h

theorem closed : Closed (part P) :=
  fun s x h => (P.invariant (class_res s x)).mp h

theorem contains (i : Fin (k+1)) (x : X.pt () k) :
    (part P).has x ↔ P.holds (atVertex X i x) :=
  P.invariant (same_class x 0 i)

theorem vertex (x : X.pt () 0) : (part P).has x ↔ P.holds x := by
  have h : atVertex X 0 x = x := by
    unfold atVertex
    rw [show Delta.point (0 : Fin 1) = Delta.ident 0 from Delta.ext fun _ => by omega]
    exact X.ident _
  exact iff_of_eq (congrArg P.holds h)

variable (f : Hom X Y) (e : ∀ x, P.holds x ↔ Q.holds (f.app x))

include e in
theorem matches_all {p : Shape 0} (x : X.pt p k) :
    (part P).has x ↔ (part Q).has (f.app x) :=
  (e _).trans (iff_of_eq (congrArg Q.holds (f.nat () (Delta.point 0) x)))

def restrict (e : ∀ x, P.holds x ↔ Q.holds (f.app x)) : Hom (part P).obj (part Q).obj :=
  cut f (U := part P) (V := part Q) (fun x => (matches_all P Q f e x).mp)

theorem restrict_equiv (i : Invertible f) : Invertible (restrict P Q f e) :=
  i.restrict (closed P) (closed Q) (matches_all P Q f e)

end
end WeakUnits.Rezk.Kan.Select
