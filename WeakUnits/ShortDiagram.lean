module
public import WeakUnits.PositiveAdjustment
public import WeakUnits.SmallRows
public import WeakUnits.ColumnIntersections

@[expose] public section

/-! # The subdiagram of points and suspended shapes on a positive wreath site -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

noncomputable section
namespace Short
variable {P Q R G : Space W.step} {S A B : Shape C}

theorem cases_short (l : S.len ≤ 1) : S = pt C ∨ ∃ t, S = susp t := by
  rcases Nat.eq_or_lt_of_le l with h|h
  · right
    obtain ⟨n,v⟩ := S
    change n = 1 at h
    subst n
    refine ⟨v 0,?_⟩
    exact congrArg (Shape.mk 1) (funext fun i => congrArg v (Subsingleton.elim i 0))
  · exact .inl (Probes.Spine.empty (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)))

def cut (P : Space W.step) (S : Shape C) : Pasting.Sub (P.obj S) :=
  ⟨fun _ => S.len ≤ 1,fun _ _ h => h⟩

def obj (P : Space W.step) : Space W.step where
  obj S := (cut P S).toSimp
  act f h := ⟨fun t => ⟨(P.act f h).app t.val,Nat.le_trans (Runs.size h.1) t.property⟩,
    fun u t => Subtype.ext ((P.act f h).natural u t.val)⟩
  ident t := Subtype.ext (P.ident t.val)
  comp f g h l t := Subtype.ext (P.comp f g h l t.val)

def inc (P : Space W.step) : Mor (obj P) P where
  val _ := ⟨fun t => t.val,fun _ _ => rfl⟩
  natural _ _ _ := rfl

theorem mono (P : Space W.step) : (inc P).Monic := fun _ _ _ _ e => Subtype.ext e

structure Pair (P Q : Space W.step) where
  v : Map (P.obj (pt C)) (Q.obj (pt C))
  e : ∀ t, Map (P.obj (susp t)) (Q.obj (susp t))
  nat : ∀ {x y n} (f : C.hom x y) (h : W.has f) (t : (P.obj (susp y)).obj n),
    (e x).app ((P.act (up f) (up_mem h)).app t) =
      (Q.act (up f) (up_mem h)).app ((e y).app t)
  endpt : ∀ {y n} (i : Nat) (hi : i ≤ 1) (t : (P.obj (susp y)).obj n),
    v.app ((P.act (vertex (susp y) i hi) (vertex_mem W i hi)).app t) =
      (Q.act (vertex (susp y) i hi) (vertex_mem W i hi)).app ((e y).app t)

theorem susp_inj {x y : C.Obj} (h : susp x = susp y) : x = y := by
  have e := (Shape.mk.inj h).2
  exact congrFun (eq_of_heq e) 0

end Short
end

end Positive
end WeakUnits.Theta
