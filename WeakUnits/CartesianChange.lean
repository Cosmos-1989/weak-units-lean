module
public import WeakUnits.CartesianLimit
public import WeakUnits.ConeRetraction
public import WeakUnits.HomotopyOnFibres

@[expose] public section

/-! # Reindexing cartesian diagrams across a natural transformation -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

namespace Diagram

variable {S : Diagram J}
open Pasting.Fork (Pair)

namespace Deform
open Pasting.Over (Cartesian)
variable {F G : Fun J J} {x : J.Obj} (f : NatMap P Q)

def CartesianAlong (s : Change F G) : Prop :=
  ∀ i, Cartesian (f.val (G.obj i)) (f.val (F.obj i))
    (f := P.res (s.val i)) (g := Q.res (s.val i)) (f.natural (s.val i))

def GoodAt (F : Fun J J) : Prop :=
  Cartesian f.onLimit (f.reindex F).onLimit
    (f := P.restrict F) (g := Q.restrict F) (f.restrict_square F)

theorem along_square (s : Change F G) (t : (P.reindex G).limit.obj n) :
    (f.reindex F).onLimit.app ((along s P).onLimit.app t) =
      (along s Q).onLimit.app ((f.reindex G).onLimit.app t) :=
  Cone.ext fun p v => f.natural (s.val p.first) (t.val p v)

theorem end_square (s : Change F G) (t : P.limit.obj n) :
    (f.reindex F).onLimit.app ((s.endMap P).app t) = (s.endMap Q).app (f.onLimit.app t) :=
  along_square f s ((P.restrict G).app t)

theorem forward (s : Change F G) (l : ∀ j, KanFibration (f.val j)) (u : ∀ j, KanObject (Q.obj j))
    (c : CartesianAlong f s) : GoodAt f F ↔ GoodAt f G := by
  have e : Cartesian (f.reindex G).onLimit (f.reindex F).onLimit (along_square f s) :=
    NatMap.cartesian (f.reindex F) (along s Q) (along s P) (f.reindex G)
      (fun i => f.natural (s.val i)) (fun i => l _) (fun i => l _) (fun i => u _) c
  have w : ∀ {m} (d : P.limit.obj m) (v : Arrow m 1),
      (f.reindex F).onLimit.app (s.across P d v) = s.across Q (f.onLimit.app d) v :=
    fun d v => Cone.ext fun p t => f.natural (s.leg p.first (t.comp v).first) _
  have z := fun x => PathObject.move f.onLimit (f.reindex F).onLimit
    (s.homotopy P) (s.homotopy Q) w ((f.reindex F).kan fun i => l _) x
    (f.restrict_square F) (end_square f s)
  exact ⟨fun a x => HEquiv.cancel_right (e ((Q.restrict G).app x)) ((z x).mp (a x)),
    fun a x => (z x).mpr ((a x).comp (e ((Q.restrict G).app x)))⟩

theorem start : GoodAt f (ident J) := fun _ => ⟨identity _,.refl _,.refl _⟩

end Deform
end Diagram
end WeakUnits.Bar
