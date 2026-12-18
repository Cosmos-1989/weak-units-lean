module
public import WeakUnits.RelativeFront

@[expose] public section

/-! # A diagrammatic weak equivalence can be inverted relative to any full lower part on which it is an isomorphism -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Descent
open Pasting.MappingCylinder
variable {L : C.Obj → Prop} {f : Mor P Q}

variable (d : Lower f L)

namespace Matches
variable {t : (P.obj x).obj n} {v : (f.tubeDiagram.obj x).obj n}

theorem move (h : Matches f L x v t) (u : Arrow m n) :
    Matches f L x ((f.tubeDiagram.obj x).act u v) ((P.obj x).act u t) := by
  rcases h with rfl|⟨k,l⟩
  · exact .inl ((f.front.val x).natural _ _)
  exact .inr ⟨k,((f.val x).natural u t).trans ((congrArg ((Q.obj x).act u) l).trans
    ((f.retract.val x).natural u v).symm)⟩

include d in
theorem act (h : Matches f L x v t) (u : C.hom y x) (w : W.has u) :
    Matches f L y ((f.tubeDiagram.act u w).app v) ((P.act u w).app t) := by
  rcases h with rfl|⟨k,l⟩
  · exact .inl (f.front.natural _ _ _)
  exact .inr ⟨d.down w k,(f.natural u w t).trans ((congrArg (Q.act u w).app l).trans
    (f.retract.natural u w v).symm)⟩

end Matches

noncomputable def project : Mor (floor d).diagram P where
  val x :=
    { app := fun t => (Matches.exists_at d t.property).choose
      natural := fun u t => Matches.one d (Matches.exists_at d (((floor d).obj x).stable u t.property)).choose_spec
        ((Matches.exists_at d t.property).choose_spec.move u) }
  natural u w t := Matches.one d (Matches.exists_at d ((floor d).stable u w t.property)).choose_spec
    (Matches.act d (Matches.exists_at d t.property).choose_spec u w)

structure Solution (f : Mor P Q) (L : C.Obj → Prop) (g : Mor P R) where
  extend : Mor f.tubeDiagram R
  agrees : ∀ {x n} {v : (f.tubeDiagram.obj x).obj n} {t : (P.obj x).obj n},
    Matches f L x v t → (extend.val x).app v = (g.val x).app t

include d in
theorem solve (e : f.Weak) (k : Fibrant R) (g : Mor P R) :
    Nonempty (Solution f L g) := by
  obtain ⟨p,b⟩ := k (floor d).embed (floor d).monic (local_floor d e) ((project d).seq g)
  refine ⟨p,?_⟩
  intro x n v t h
  have j : ((floor d).obj x).has v := h.elim (fun a => .inr ⟨_,a⟩) (fun a => .inl a.1)
  exact (congrArg (fun a : Mor (floor d).diagram R => (Mor.val a x).app (m := n) ⟨v,j⟩) b).trans
    (congrArg (g.val x).app (Matches.one d (Matches.exists_at d j).choose_spec h))

end Descent

end Positive
end WeakUnits.Theta
