module
public import WeakUnits.PositiveAmbient
public import WeakUnits.ClassRecognition

@[expose] public section

/-! # Natural vertex labellings of selected nerves and all their hom families -/
namespace WeakUnits.Cells
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Fibres Theta.Positive
variable {B : Type} {n d : Nat} {S : Signature B d} {i j : Fin 4} {a b c : B}
namespace Family
noncomputable section

structure Values {F : Family S n} (G : Grids F) (X : Pre (theta n)) where
  val : ∀ {a x} (t : (F.nerve a).obj x), G.has t → (X.obj x).obj 0
  natural : ∀ {a x y} (f : (theta n).hom x y) (u : (site n).has f)
    (t : (F.nerve a).obj y) (ht : G.has t),
    val ((F.nerve a).res f t) (G.res f t u ht) = (X.act f).app (val t ht)

theorem Values.congr {F : Family S n} {G : Grids F} {X : Pre (theta n)} (p : Values G X)
    {a x} {s t : (F.nerve a).obj x} {u : G.has s} {v : G.has t}
    (e : s = t) : p.val s u = p.val t v := by cases e; rfl

namespace Mark
variable {F : Family S (n+1)} {A : Layer S} (M : Mark F A) (G : Grids M.inside)
    (h : d < 4) {L : Layer A.next} (N : Mark M.inside L)
    {X : Pre (theta (n+1))} (p : Values (M.select G h) X)
    (w : ∀ {a} (t : L.X a), G.has (a := a) (x := (theta n).pt) (N.val t))
    {x y z : A.X a}

def down : Values G (Boundary.under X) where
  val {a _} t ht := p.val (a := a.wall) t.val
    (M.suspend G h (p := a.src) (q := a.tgt) t ht)
  natural {a _ _} f u t ht := p.natural (a := a.wall) (up f) (up_mem u) t.val
    (M.suspend G h (p := a.src) (q := a.tgt) t ht)

def tip (x : A.X a) : (Outer.ob X).obj 0 :=
  p.val (a := a) (x := (theta (n+1)).pt) (M.val x) (M.point G h x)

def lab {a : A.Ends} (t : L.X a) : (Outer.arr X).obj 0 :=
  (M.down G h p).val (a := a) (x := (theta n).pt) (N.val t) (w t)

end Mark
end
end Family
end WeakUnits.Cells
