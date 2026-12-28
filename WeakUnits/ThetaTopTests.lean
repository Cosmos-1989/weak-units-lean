module
public import WeakUnits.ThetaAxisTests

@[expose] public section

/-! # Direct upper truncation by taking prescribed homs repeatedly -/

namespace WeakUnits.Theta.Direct
open Site Pasting
noncomputable section
variable {C : Cat} {n : Nat}
open Strings Collapse.Wreath
variable {X : Pre (wreath C)} {m : Nat}

abbrev Objects (X : Pre (wreath C)) := (X.obj (pt C)).obj 0

def fibre (X : Pre (wreath C)) (a b : Objects X) (x : C.Obj) : Simp where
  obj m := {v : (X.obj (susp x)).obj m //
    (X.act (source x)).app v = (X.obj (pt C)).act (Graph.collapse m) a ∧
    (X.act (target x)).app v = (X.obj (pt C)).act (Graph.collapse m) b}
  act u v := ⟨(X.obj (susp x)).act u v.val,
    ((X.act (source x)).natural u v.val).trans
      ((congrArg ((X.obj (pt C)).act u) v.property.1).trans ((X.obj (pt C)).comp u _ a)),
    ((X.act (target x)).natural u v.val).trans
      ((congrArg ((X.obj (pt C)).act u) v.property.2).trans ((X.obj (pt C)).comp u _ b))⟩
  ident v := Subtype.ext ((X.obj (susp x)).ident v.val)
  comp u w v := Subtype.ext ((X.obj (susp x)).comp u w v.val)

theorem fixed {x y : C.Obj} (X : Pre (wreath C)) (f : C.hom x y) (i : Nat) (h : i ≤ 1)
    (t : (X.obj (susp y)).obj m) :
    (X.act (vertex (susp x) i h)).app ((X.act (up f)).app t) =
      (X.act (vertex (susp y) i h)).app t :=
  (X.comp _ _ t).trans (congrArg (fun v => (X.act v).app t) (point_one rfl))

def hom (X : Pre (wreath C)) (a b : Objects X) : Pre C where
  obj := fibre X a b
  act f := {
    app := fun t => ⟨(X.act (up f)).app t.val,
      (fixed X f 0 (Nat.le_succ _) t.val).trans t.property.1,
      (fixed X f 1 (Nat.le_of_eq rfl) t.val).trans t.property.2⟩
    natural := fun u t => Subtype.ext ((X.act (up f)).natural u t.val) }
  ident t := Subtype.ext ((inner X).ident t.val)
  comp f g t := Subtype.ext ((inner X).comp f g t.val)

def Top : (n : Nat) → Pre (theta n) → Prop :=
  Nat.rec (motive := fun n => Pre (theta n) → Prop)
    (fun T => ∃ (D : Type) (p : Map (T.obj ()) (discrete D)), HEquiv p)
    (fun n recTop T => ∀ a b : Objects (C := theta n) T, recTop (hom T a b))

def Models (T : Pre (theta n)) : Prop := Segal T ∧ Axes n T ∧ Top n T

open Positive Positive.Rect.Multi
theorem hom_eq (T : Pre (wreath C)) (a b : Objects T) : hom T a b = Outer.Action.hom T a b := rfl

theorem top_iff {T : Pre (theta n)} (k : Outer.CompleteSegal T) :
    Top n T ↔ Rect.Multi.Top T := by
  induction n with
  | zero =>
    constructor
    · rintro ⟨D,p,e⟩
      exact Pasting.Truncated.pull (object_kan k.fibrant.injective ()) e (discrete_truncated D)
    intro h
    exact ⟨_,(T.obj ()).quotient,.of_trivial h⟩
  | succ n ih =>
    rw [Rect.Multi.top_iff k]
    change (∀ a b : Objects (C := theta n) T, Top n (hom T a b)) ↔ _
    exact forall_congr' fun a => forall_congr' fun b => ih (k.hom a b)

theorem models_iff (T : Pre (theta n)) : Models T ↔ (truncated n).contains T := by
  rw [Models,← and_assoc,complete_iff]
  exact and_congr_right fun k => top_iff k

end
end WeakUnits.Theta.Direct
