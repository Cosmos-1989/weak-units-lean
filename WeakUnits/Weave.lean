module
public import WeakUnits.LowerProducts

@[expose] public section

/-! # Interleaving the actions of two factors -/
namespace WeakUnits.Rewriting
open Cube Marked

variable {P : Rules} {Z : Three P} {I J : Type} {d : Axis}
    {x x' y y' : Cell P} {p : Script Z I} {q : Script Z J}
    {u v : Script Z (I ⊕ J)} {a b : Action Z}

inductive Weave (d : Axis) :
    Cell P → Cell P → Script Z I → Script Z J → Script Z (I ⊕ J) → Prop where
  | nil (x y : Cell P) : Weave d x y [] [] []
  | left {x y : Cell P} {p : Script Z I} {q : Script Z J} {u : Script Z (I ⊕ J)} (i : I) (a : Action Z) (e : x = a.atSide false)
      (m : Weave d (a.atSide true) y p q u) :
      Weave d x y ((i,a)::p) q ((.inl i,d.L.mount y a)::u)
  | right {x y : Cell P} {p : Script Z I} {q : Script Z J} {u : Script Z (I ⊕ J)} (j : J) (b : Action Z) (e : y = b.atSide false)
      (m : Weave d x (b.atSide true) p q u) :
      Weave d x y p ((j,b)::q) ((.inr j,d.R.mount x b)::u)

namespace Weave

theorem off_left (d : Axis) (x : Cell P) (r : Run3 y (plain q) y') :
    Weave d x y ([] : Script Z I) q (d.R.named x Sum.inr q) := by
  induction q generalizing y with
  | nil => exact .nil _ _
  | cons t q ih =>
    obtain ⟨e,k⟩ := Run3.cons_iff.mp r
    exact .right _ _ e (ih k)

theorem packed (d : Axis) (r : Run3 x (plain p) x') (s : Run3 y (plain q) y') :
    Weave d x y p q (d.packed y x' p q) := by
  induction p generalizing x with
  | nil =>
    obtain rfl := Run3.empty.mp r
    exact off_left _ _ s
  | cons t p ih =>
    obtain ⟨e,k⟩ := Run3.cons_iff.mp r
    exact .left _ _ e (ih k)

theorem slide (r : Run3 x (plain p) x') (j : J) (e : d.Fits x (b.atSide false)) :
    Reach ((Sum.inr j,d.R.mount x b)::d.L.named (b.atSide true) Sum.inl p)
      (d.L.named (b.atSide false) Sum.inl p ++ [(Sum.inr j,d.R.mount x' b)]) := by
  induction p generalizing x with
  | nil =>
    obtain rfl := Run3.empty.mp r
    exact .refl _
  | cons t p ih =>
    rcases t with ⟨i,a⟩
    obtain ⟨rfl,k⟩ := Run3.cons_iff.mp r
    exact (Reach.step (.first (Sum.inr j) (Sum.inl i) _ (Axis.cross e).reverse)).trans
      ((ih k (e.replace (a.parallel _ _) (.refl _))).cons _)

theorem normal (m : Weave d x y p q u) (e : d.Fits x y)
    (r : Run3 x (plain p) x') (s : Run3 y (plain q) y') :
    Reach u (d.packed y x' p q) := by
  induction m with
  | nil =>
    obtain rfl := Run3.empty.mp r
    exact .refl _
  | left i a f m ih =>
    subst_vars
    exact (ih (e.replace (a.parallel _ _) (.refl _)) (Run3.cons_iff.mp r).2 s).cons _
  | @right x y p q u j b f m ih =>
    subst y
    have n := (ih (e.replace (.refl _) (b.parallel _ _)) r (Run3.cons_iff.mp s).2).cons
      (Sum.inr j,d.R.mount x b)
    apply n.trans
    have a := (slide r j e).suffix (d.R.named x' Sum.inr q)
    rw [List.append_assoc] at a
    exact a

theorem other (d : Axis) (r : Run3 x (plain p) x') (s : Run3 y (plain q) y') :
    Weave d x y p q (d.R.named x Sum.inr q ++ d.L.named y' Sum.inl p) := by
  induction q generalizing y with
  | nil =>
    obtain rfl := Run3.empty.mp s
    simpa [Axis.packed,Slot.named] using (packed (q := ([] : Script Z J)) d r (Run3.nil _))
  | cons t q ih =>
    obtain ⟨e,k⟩ := Run3.cons_iff.mp s
    exact .right _ _ e (ih k)

theorem reverse_order (e : d.Fits x y) (r : Run3 x (plain p) x') (s : Run3 y (plain q) y') :
    Reach (d.packed y x' p q) (d.R.named x Sum.inr q ++ d.L.named y' Sum.inl p) :=
  ((other d r s).normal e r s).symm

end Weave
end WeakUnits.Rewriting
