module
public import WeakUnits.EndBoundary

@[expose] public section

/-! # Filling a coherent square on a simplex and recovering its values on degenerate strings -/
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

theorem square : (s.rim p q).post (f.on p) = (provided s.base p).restr (frame u n) := by
  apply PartialMap.ext
  intro m t h
  rcases h with a|a
  · exact (congrArg (f.on p).app (PartialMap.first _ _ (s.same p q) t a)).trans
      ((f.comm p t.1 _).trans (congrArg (F.move p t.1).app
        ((q.val _ (drop (X := nerve J) (u := t.1) a.1 p)).over t.2 a.2)))
  exact (congrArg (f.on p).app (PartialMap.second _ _ (s.same p q) t a)).trans
      ((f.comm p t.1 _).trans (congrArg (F.move p t.1).app (s.comm _ t.2 a)))

structure Fill where
  cell : PartialMap (inner V n) (E.atString p)
  rim : cell.restr (frame u n) = s.rim p q
  image : cell.post (f.on p) = provided s.base p

variable {s p q} (a : s.Fill p q)

theorem Fill.old_val (v : Arrow m n) (h : ¬ Onto v) (t : X.obj m) (k : V.has t) :
    a.cell.val (m := m) (v,t) k = (E.move p v).app
      ((q.val _ (drop (X := nerve J) (u := v) h p)).val t k) :=
  (val_eq a.rim (v,t) (.inl ⟨h,k⟩)).trans (PartialMap.first _ _ (s.same p q) (v,t) ⟨h,k⟩)

theorem Fill.provided_val (v : Arrow m n) (t : X.obj m) (k : U.has t) :
    a.cell.val (m := m) (v,t) (u t k) = (E.move p v).app (s.top.val (p.res v) t k) :=
  (val_eq a.rim (v,t) (.inr k)).trans (PartialMap.second _ _ (s.same p q) (v,t) k)

noncomputable def Fill.fresh (v : Arrow m n) (h : Onto v) : s.Entry (p.res v) where
  val t k := ((E.bij p h m).2 (a.cell.val (v,t) k)).choose
  agree t k := (E.bij p h m).1
    (((E.bij p h m).2 _).choose_spec.trans (a.provided_val v t k))
  over t k := (F.bij p h m).1 ((f.comm p v _).symm.trans
    ((congrArg (f.on p).app ((E.bij p h m).2 _).choose_spec).trans (val_eq a.image (v,t) k)))

noncomputable def Fill.entry (v : Arrow m n) : s.Entry (p.res v) := by
  classical
  exact if h : Onto v then a.fresh v h else q.val _ (drop (X := nerve J) (u := v) h p)

theorem Fill.project (v : Arrow m n) (t : X.obj m) (k : V.has t) :
    (E.move p v).app ((a.entry v).val t k) = a.cell.val (m := m) (v,t) k := by
  unfold entry
  by_cases h : Onto v
  · erw [dite_eq_left h]
    exact ((E.bij p h m).2 _).choose_spec
  erw [dite_eq_right h]
  exact (a.old_val v h t k).symm

end Square
end Bifunctor
end WeakUnits.Bar
