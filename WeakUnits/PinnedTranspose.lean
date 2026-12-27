module
public import WeakUnits.ForkRestriction

@[expose] public section

/-! # Pinned extension with all vertical parameters in the codomain -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open CSS (row rowMap spine walking origin)
open Rows (act)
variable {Z : Space.{1} 1} {T : Space.{u} 0}
namespace Pin
open Repeat
variable {A B D : Space.{0} 1} {a : Hom (row 1) A} {b : Hom (row 1) B} {i : Hom A B}

def Fixed {X : Space.{v} 1} (a : Hom (row 1) A) (t : Hom A X) :=
  (rowMap stop).comp (a.comp t) = a.comp t

def toPower (f : Hom T (MapSpace A Z)) : Hom A (power (vert 1 T) Z) :=
  transpose (spread f)

def toMap (f : Hom A (power (vert 1 T) Z)) : Hom T (MapSpace A Z) :=
  narrow (transpose f)

theorem power_map (g : Hom A (power (vert 1 T) Z)) : toPower (toMap g) = g := by
  unfold toMap toPower
  rw [spread_narrow,twice]

theorem map_power (g : Hom T (MapSpace A Z)) : toMap (toPower g) = g := by
  unfold toMap toPower
  rw [twice]
  exact narrow_spread g

theorem to_pre (g : Hom T (MapSpace B Z)) (i : Hom A B) :
    toPower (g.comp (restrict i Z)) = i.comp (toPower g) := by
  unfold toPower restrict
  exact (congrArg transpose (spread_post g (pre i Z))).trans (transpose_pre _ _)

theorem to_side (g : Hom T (MapSpace A Z)) (U : Part T) :
    toPower ((incl U).comp g) = (toPower g).comp (pre (incl (side 1 U)) Z) := rfl

theorem fixed_iff (a : Hom (row 1) A) (g : Hom T (MapSpace A Z)) :
    Fixed a (toPower g) ↔ Lands (maps a Z) g := by
  unfold Fixed
  rw [← to_pre,← to_pre]
  exact ⟨fun e {_ _} x => app_eq ((map_power _).symm.trans
    ((congrArg toMap e).trans (map_power _))) x,fun v => congrArg toPower (Hom.ext v)⟩

def Solve {X Y : Space.{1} 1} (a : Hom (row 1) A) (i : Hom A B) (f : Hom X Y) :=
  ∀ (u : Hom A X) (v : Hom B Y), Fixed a u → u.comp f = i.comp v →
    ∃ w : Hom B X, i.comp w = u ∧ w.comp f = v

theorem power_inj {u v : Hom T (MapSpace A Z)} (h : toPower u = toPower v) : u = v :=
  (map_power _).symm.trans ((congrArg toMap h).trans (map_power _))

theorem solve (a : Hom (row 1) A) (i : Hom A B) (Z : Space.{1} 1) :
    Trivial (forget a i Z) ↔ ∀ {T : Space.{0} 0} (U : Part T),
      Solve a i (pre (incl (side 1 U)) Z) := by
  rw [test]
  constructor
  · intro h T U u v k e
    have fixed : Lands (maps a Z) (toMap u) := (fixed_iff a (toMap u)).mp (by rw [power_map]; exact k)
    have j : (toMap v).comp (restrict i Z) = (incl U).comp (toMap u) := by
      apply power_inj
      rw [to_pre,to_side,power_map,e]
      exact congrArg (Hom.comp i) (power_map (T := U.obj) v)
    obtain ⟨w,l,r⟩ := h _ fixed U _ j
    exact ⟨toPower w,(to_pre _ _).symm.trans ((congrArg toPower r).trans (power_map _)),
      (to_side w U).symm.trans ((congrArg toPower l).trans (power_map _))⟩
  intro h T u e U v j
  have k := congrArg toPower j.symm
  rw [to_pre,to_side] at k
  obtain ⟨w,l,r⟩ := h U _ _ ((fixed_iff a u).mpr e) k
  refine ⟨toMap w,power_inj ?_,power_inj ?_⟩
  · rw [to_side,power_map,r]
  rw [to_pre,power_map,l]

end Pin

end MG

end
end WeakUnits.Rezk.Kan
