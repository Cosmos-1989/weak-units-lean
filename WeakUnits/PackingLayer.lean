module
public import WeakUnits.PackingVertices

@[expose] public section

/-! # Associativity and interchange descend along an injective map on each fibre -/
namespace WeakUnits.Cells.Native.Pack
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Fibres (Ops Strict)
noncomputable section
variable {B : Type} {C : B → Type} {n d e w v : Nat} {S : Signature B d w}
    {T : ∀ a, Signature (C a) e v} {a b c : B} {i j : Fin w}
    {L : ∀ a, Layer (T a)} {U : ∀ a, Tower v (L a).next n}
    {s : ∀ a, C a} {h : d < w} {k : e < v}
variable (P : Data S (towers k L U) s) {X Y : Shape (theta n)} {t u : (theta n).Obj}
theorem induced {F : B → Type} {Q : Layer S} (m : Ops F S.P)
    (g : ∀ a, F a → Q.X a) (inj : ∀ a, Function.Injective (g a))
    (mul : ∀ {i a b c} (p : S.P i a b c) (u : F a) (v : F b),
      Q.op p (g a u) (g b v) = g c (m p u v)) : Strict (P := S.P) m := by
  constructor
  · intro i a b c l t u ab lc bc at' x y z
    apply inj
    rw [← mul,← mul,← mul,← mul]
    exact Q.laws.1 ab lc bc at' _ _ _
  · intro i j a b c d e f g l t k ab cd ef ac bd gl x y z w
    apply inj
    rw [← mul,← mul,← mul,← mul,← mul,← mul]
    exact Q.laws.2 k ab cd ef ac bd gl _ _ _ _

def layer : Layer S where
  X := vertexType L s
  op := op P
  laws := by
    apply induced (Q := (system P).atShape (pt (theta n))) (op P)
      (fun a => String.point (U a).system)
    · intro a x y e
      exact congrArg (fun z : Row U s a (pt (theta n)) => z.node 0 (Nat.le_refl _)) e
    · exact fun p x y => point P p x y

def wall (a : (layer P).Ends) : (L a.wall).Ends :=
  bd (A := L a.wall) (a := s a.wall) a.src a.tgt

abbrev label (t : (theta n).Obj) (a : (layer P).Ends) :=
  ((U a.wall).system.atShape t).X (wall P a)

def bead {a : (layer P).Ends} (u : label P t a) : Row U s a.wall (susp t) :=
  String.bead (N := (U a.wall).system) (b := wall P a) u

theorem bead_inj {a : (layer P).Ends} {u v : label P t a} (e : bead P u = bead P v) : u = v :=
  Decoding.bead_one (N := (U a.wall).system) e

end
end WeakUnits.Cells.Native.Pack
