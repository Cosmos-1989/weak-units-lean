module
public import WeakUnits.PackingSystems

@[expose] public section

/-! # Reading the layer of objects from an operation on strings -/
namespace WeakUnits.Cells.Native.Pack
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Fibres (Ops Strict)
noncomputable section
variable {B : Type} {C : B → Type} {n d e w v : Nat} {S : Signature B d w}
    {T : ∀ a, Signature (C a) e v} {a b c : B} {i j : Fin w}
    {L : ∀ a, Layer (T a)} {U : ∀ a, Tower v (L a).next n}
    {s : ∀ a, C a} {h : d < w} {k : e < v}
variable (P : Data S (towers k L U) s) {X Y : Shape (theta n)} {t u : (theta n).Obj}
abbrev vertexType (L : ∀ a, Layer (T a)) (s : ∀ a, C a) (a : B) := (L a).X (s a)
abbrev Row (U : ∀ a, Tower v (L a).next n) (s : ∀ a, C a) (a : B)
    (X : Shape (theta n)) := String (U a).system (s a) X

def product (p : S.P i a b c) (x : Row U s a X) (y : Row U s b X) : Row U s c X :=
  P.op X p x y

theorem natural (p : S.P i a b c) (x : Row U s a Y) (y : Row U s b Y)
    (f : Theta.Hom X Y) (l : (site n).step.has f) :
    (product P p x y).along k f l = product P p (x.along k f l) (y.along k f l) :=
  P.natural p f l x y

def op (p : S.P i a b c) (x : vertexType L s a) (y : vertexType L s b) : vertexType L s c :=
  (product P p (String.point (U a).system x) (String.point (U b).system y)).node 0 (Nat.le_refl _)

theorem point (p : S.P i a b c) (x : vertexType L s a) (y : vertexType L s b) :
    product P p (String.point (U a).system x) (String.point (U b).system y) =
      String.point (U c).system (op P p x y) :=
  (String.point_empty _).symm

theorem at_vertex (p : S.P i a b c) (x : Row U s a X) (y : Row U s b X)
    (m : Nat) (l : m ≤ X.len) :
    (product P p x y).node m l = op P p (x.node m l) (y.node m l) := by
  have e (a : B) (u : Row U s a X) :
      u.along k (Strings.vertex X m l) (vertex_mem (site n) m l) =
        String.point (U a).system (u.node m l) :=
    String.ext (fun _ _ => rfl) (fun j => Fin.elim0 j)
  have g := (e c (product P p x y)).symm.trans (natural P p x y _ (vertex_mem (site n) m l))
  rw [e,e,point] at g
  exact congrArg (fun z => z.node 0 (Nat.le_refl _)) g

end
end WeakUnits.Cells.Native.Pack
