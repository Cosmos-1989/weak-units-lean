module
public import WeakUnits.StrictProductUniqueness

@[expose] public section

/-! # Explicit contractible factors and the two strict translation tests -/
namespace WeakUnits.Cells.Native.J
noncomputable section
open Tower (Strict)
open Tower.Coord
variable {width : Nat} {B : Type} {d n : Nat} {S : Signature B d width}
    {A : Layer S} {a : B} {U : Tower width A.next n} {h : d < width}
    {x : A.X a} {e : d+1+n ≤ width} {q : U.layer.X (bd x x)}
open Tower.Tensor
namespace Actions
def Covers {C : Type} {T : Signature C d width} {f : FaceMap S T}
    {X : Tower width S n} {Y : Tower width T n} (p : Strict f X Y) : Prop :=
  Strict.rec (motive := fun _ _ _ _ => Prop)
    (fun b => ∀ a, Function.Injective (b.val a) ∧ Function.Surjective (b.val a))
    (fun b _ ih => (∀ a, Function.Surjective (b.val a)) ∧ ih) p

abbrev wall (S : Signature B d width) (a : B) := Slice.atWall S a
abbrev root (d : Nat) (width : Nat := 4) := FaceMap.ident (Slice.signature (directions := width) d)

structure Span (X : Tower width S n) (a : B) where
  dom : Tower width (Slice.signature (directions := width) d) n
  projection : Strict (wall S a) dom X
  action : Strict (wall S a) dom X

def Span.Regular {X : Tower width S n} {a : B} (u : Span X a) : Prop :=
  Cellular u.dom ∧ Covers u.projection ∧
  u.projection.preservesCells ∧ u.projection.cellDK ∧ u.action.preservesCells

def Span.Equivalence {X : Tower width S n} {a : B} (u : Span X a) : Prop :=
  u.Regular ∧ u.action.cellDK

theorem leftOp (h : d < width) (x y : A.X a) :
    Operation ⟨d,h⟩ ((root (d+1) width).seq (wall A.next (bd x x))) (wall A.next (bd x y))
      (wall A.next (bd x y)) :=
  ⟨fun _ => high h x x y,fun v => False.elim v⟩

theorem rightOp (h : d < width) (x y : A.X a) :
    Operation ⟨d,h⟩ (wall A.next (bd y x)) ((root (d+1) width).seq (wall A.next (bd x x)))
      (wall A.next (bd y x)) :=
  ⟨fun _ => high h y x x,fun v => False.elim v⟩


variable (R : Rules width)

def leftSpan (h : d < width) (t : Choice e U q) (y : A.X a) : Span U (bd x y) :=
  let P := R.prod (root (d+1) width) (wall A.next (bd x y)) (point _ _ e) U
  ⟨P.obj,P.snd,R.mul (leftOp h x y) (R.compose P.fst t.map) P.snd⟩

def rightSpan (h : d < width) (t : Choice e U q) (y : A.X a) : Span U (bd y x) :=
  let P := R.prod (wall A.next (bd y x)) (root (d+1) width) U (point _ _ e)
  ⟨P.obj,P.fst,R.mul (rightOp h x y) P.fst (R.compose P.snd t.map)⟩

def translationTest (h : d < width) (t : Choice e U q) : Prop :=
  equivalent U (bd x x) (U.layer.op (high h x x x) q q) q ∧
    (∀ y, (leftSpan R h t y).Equivalence) ∧ ∀ y, (rightSpan R h t y).Equivalence

theorem covers_of {C : Type} {T : Signature C d width} {f : FaceMap S T}
    {X : Tower width S n} {Y : Tower width T n} {p : Strict f X Y}
    (v : p.FibreCover) : Covers p := by
  induction p with
  | last b => exact v
  | step b _ ih =>
    rw [Strict.FibreCover] at v
    exact ⟨v.1,ih v.2⟩

end Actions
end
end WeakUnits.Cells.Native.J
