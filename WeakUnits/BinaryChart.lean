module
public import WeakUnits.LowerChart
public import WeakUnits.ChangeAlphabet

@[expose] public section

/-! # Binary charts for products with prescribed degenerate lower boundary -/
namespace WeakUnits.Cells.Plane
open Native
variable {B O : Type} {d : Nat} {S : Signature B d} {A : Layer S}
    {U : Layer (objects O).next} {V : Layer U.next}
noncomputable section

open Theta Theta.Site Theta.Positive Theta.Collapse Theta.Collapse.Wreath Theta.Strings
open Native.Diagram Native.FreeSource Theta.Positive.PureSite
open Band Panel Native.String Family.Mark
open PureSite.Binary
namespace Chart
variable {G : U.Ends → Type} {x y z : Tile G}

variable {i : Fin 2} {C : IndexShape}

abbrev Labels (G : U.Ends → Type) (a : (siteCat 2).Obj) := (pureNerve (two G)).obj a

def Covers (D : CollapseMap i C) (s : Labels G (pos i)) (t : Labels G (place C)) : Prop :=
  ∀ {a : (siteCat 2).Obj} (f : (siteCat 2).hom a (pos i)) (p : (basePart i).has f),
    (pureNerve (two G)).res f s = (pureNerve (two G)).res (D.res f p) t

structure Picture (i : Fin 2) (x y z : Tile G) where
  chart : Labels G (pos i)
  first : (pureNerve (two G)).res (port i 0).val chart = disk x
  second : (pureNerve (two G)).res (port i 1).val chart = disk y
  value : (pureNerve (two G)).res (Binary.product i) chart = disk z

variable {Y : Pre (siteCat 2)} (v : Comparison.Scene G Y 0)

theorem projected (D : CollapseMap i C) {s : Labels G (pos i)} {t : Labels G (place C)}
    (k : Covers D s t) :
    (down i Y).app (v.val s trivial) = (D.mask Y).app (v.val t trivial) := by
  apply Site.Label.ext
  intro a f p
  exact (v.natural f s trivial).symm.trans
    ((v.congr _ _ (k f p)).trans (v.natural (D.res f p) t trivial))

abbrev eval (t : Tile G) := v.val (disk t) trivial

namespace Picture
variable (r : Picture i x y z)

theorem left : (Y.act (port i 0).val).app (v.val r.chart trivial) = eval v x :=
  (v.natural _ r.chart trivial).symm.trans (v.congr _ _ r.first)

theorem right : (Y.act (port i 1).val).app (v.val r.chart trivial) = eval v y :=
  (v.natural _ r.chart trivial).symm.trans (v.congr _ _ r.second)

theorem total : (Y.act (Binary.product i)).app (v.val r.chart trivial) = eval v z :=
  (v.natural _ r.chart trivial).symm.trans (v.congr _ _ r.value)

end Picture

end Chart

end
end WeakUnits.Cells.Plane
