module
public import WeakUnits.FiniteTowerCategory
public import WeakUnits.UnitPairing

@[expose] public section

/-! # Strict binary products of recursive nonunital globular categories -/
namespace WeakUnits.Cells.Native.Globular.Products
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Tower Tower.Tensor
noncomputable section
variable {n : Nat} {X Y Z W : Model n}

abbrev base (n : Nat) := FaceMap.ident (initial n)

def binary (X Y : Model n) : Model n :=
  ⟨(product (base n) (base n) X.val Y.val).obj,
    recursive (base n) (base n) X.property Y.property⟩

def first (X Y : Model n) : Arrow (binary X Y) X :=
  Arrow.pack (first_marked (base n) (base n) X.property Y.property)

def second (X Y : Model n) : Arrow (binary X Y) Y :=
  Arrow.pack (second_marked (base n) (base n) X.property Y.property)

def pair (p : Arrow Z X) (q : Arrow Z Y) : Arrow Z (binary X Y) :=
  Arrow.pack (zip_marked (l := base n) (f := base n) (g := base n)
    (s := p.read) (t := q.read) Z.property X.property Y.property p.marked q.marked)

theorem projections (p : Arrow Z X) (q : Arrow Z Y) :
    (pair p q).seq (first X Y) = p ∧ (pair p q).seq (second X Y) = q := by
  have e := zip_proj (l := base n) (f := base n) (g := base n) p.read q.read
  constructor
  · apply Arrow.ext
    unfold pair first
    erw [Arrow.read_seq, Arrow.read_pack, Arrow.read_pack]
    exact e.1
  · apply Arrow.ext
    unfold pair second
    erw [Arrow.read_seq, Arrow.read_pack, Arrow.read_pack]
    exact e.2

theorem eta (p : Arrow Z (binary X Y)) :
    pair (p.seq (first X Y)) (p.seq (second X Y)) = p := by
  apply Arrow.ext
  unfold pair first second
  erw [Arrow.read_pack, Arrow.read_seq, Arrow.read_seq, Arrow.read_pack, Arrow.read_pack]
  exact zip_eta p.read

theorem ext (p q : Arrow Z (binary X Y)) (e : p.seq (first X Y) = q.seq (first X Y))
    (f : p.seq (second X Y) = q.seq (second X Y)) : p = q := by
  calc
    p = _ := (eta p).symm
    _ = _ := congr (congrArg pair e) f
    _ = q := eta q

def onArrows (p : Arrow X Z) (q : Arrow Y W) : Arrow (binary X Y) (binary Z W) :=
  pair ((first X Y).seq p) ((second X Y).seq q)

end
end WeakUnits.Cells.Native.Globular.Products
