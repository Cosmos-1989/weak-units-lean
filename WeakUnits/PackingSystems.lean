module
public import WeakUnits.ShiftedRestrictions
public import WeakUnits.StrictNerveInversion

@[expose] public section

/-! # Indexed nerves with additional strictly commuting products -/
namespace WeakUnits.Cells.Native.Pack
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Fibres (Ops Strict)
noncomputable section
variable {B : Type} {C : B → Type} {n d e w v : Nat} {S : Signature B d w}
    {T : ∀ a, Signature (C a) e v} {a b c : B} {i j : Fin w}
    {L : ∀ a, Layer (T a)} {U : ∀ a, Tower v (L a).next n}
    {s : ∀ a, C a} {h : d < w} {k : e < v}
abbrev carrier (V : ∀ a, Tower v (T a) n) (s : ∀ a, C a) (t : (theta n).Obj) (a : B) :=
  ((V a).system.atShape t).X (s a)

/-- The operations to be added are specified on families of positive shapes.
Their interaction with every inner operation will follow from naturality. -/
structure Data (S : Signature B d w) (V : ∀ a, Tower v (T a) n) (s : ∀ a, C a) where
  op : ∀ t, Ops (carrier V s t) S.P
  laws : ∀ t, Strict (P := S.P) (Y := carrier V s t) (op t)
  natural : ∀ {t u : (theta n).Obj} {i a b c} (p : S.P i a b c)
    (f : (theta n).hom t u) (l : (site n).has f) (x : carrier V s u a) (y : carrier V s u b),
    ((V c).system.pull f l).val (s c) (op u p x y) =
      op t p (((V a).system.pull f l).val (s a) x) (((V b).system.pull f l).val (s b) y)

def system {V : ∀ a, Tower v (T a) n} (P : Data S V s) : System S (site n) where
  atShape t := ⟨carrier V s t,P.op t,P.laws t⟩
  pull f l := {
    val a := ((V a).system.pull f l).val (s a)
    mult p x y := P.natural p f l x y }
  unit := fun {_ a} x => (V a).system.unit x
  comp := fun {_ _ _ a} f g l m x => (V a).system.comp f g l m x

def same (S : Signature B d w) : Shift S S :=
  ⟨0,rfl,Nat.le_refl _,id,fun p => p⟩

structure Realizes (N : System S (site n)) where
  obj : Tower w S n
  iso : Shift.Compare (same S) obj.system N

abbrev towers (k : e < v) (L : ∀ a, Layer (T a)) (U : ∀ a, Tower v (L a).next n) :=
  fun a => Tower.step k (L a) (U a)

end
end WeakUnits.Cells.Native.Pack
