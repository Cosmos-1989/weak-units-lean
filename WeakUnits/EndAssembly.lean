module
public import WeakUnits.EndFiller

@[expose] public section

/-! # From objectwise lifts on simplex frames to lifts of coherent families -/
namespace WeakUnits.Bar
open Ordinary Pasting
variable {J K L : Category.{0,0}} {m n k : Nat}

open Theta.Site (simplexMap)
variable {X Y Z : Simp} {P Q R : Diagram J}

open Pasting.Skeleta
variable {A B G : Simp} {U V : Sub X}

namespace Bifunctor
variable {E F G : Bifunctor J}

open Theta (times)
namespace Square
variable {f : NatMap E F} {u : Below U V} (s : Square f u)
variable (p : String J n) (q : s.bundle.Choice (sk (nerve J) n))

variable {s p q} (a : s.Fill p q)

theorem Fill.bound (d : ¬ (sk (nerve J) n).has p) (w : Arrow m n)
    (h : (sk (nerve J) n).has (p.res w)) : a.entry w = q.val _ h := by
  have g := (old_iff (X := nerve J) d w).mp h
  exact dite_eq_right (show ¬ Onto w from g)

noncomputable def Fill.chart (d : ¬ (sk (nerve J) n).has p) : Bundle.Chart q p where
  val := a.entry
  bound w h := a.bound d w h
  ok := by
    intro l m v w g e t h
    obtain rfl := eq_of_heq e
    by_cases k : Onto w
    · apply (E.bij p k l).1
      exact ((E.move p w).natural v _).trans
        ((congrArg ((E.atString p).act v) (a.project w t h)).trans
          ((a.cell.natural v (w,t) h).symm.trans
            ((a.project (v.comp w) (X.act v t) (V.stable v h)).symm.trans
              (E.move_mul p w v _).symm)))
    have h1 := drop (X := nerve J) k p
    have h2 := (sk (nerve J) n).stable v h1
    erw [a.bound d w h1,a.bound d (v.comp w) h2]
    exact q.ok v (p.res w) h1 _ HEq.rfl t h

variable (s)

theorem solve (k : ∀ a b n, Lifts (f.val a b) (frame u n)) :
    ∃ z : Family E V,
      (∀ {n} (p : String J n) t h, z.val p t (u t h) = s.top.val p t h) ∧
      (∀ {n} (p : String J n) t h, (f.on p).app (z.val p t h) = s.base.val p t h) := by
  have r : s.bundle.Fills := by
    intro n q p d
    obtain ⟨t,i,j⟩ := k p.first p.last n (s.rim p q) (provided s.base p) (s.square p q)
    exact ⟨Fill.chart (s := s) (p := p) (q := q) ⟨t,i,j⟩ d⟩
  let z := Bundle.assemble r
  exact ⟨⟨fun p => (z.val p trivial).val,
    fun v p t h => z.ok v p trivial _ HEq.rfl t h⟩,fun p => (z.val p trivial).agree,
      fun p => (z.val p trivial).over⟩

end Square
end Bifunctor
end WeakUnits.Bar
