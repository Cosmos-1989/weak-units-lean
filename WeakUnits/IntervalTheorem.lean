module
public import WeakUnits.IntervalTranspose

@[expose] public section

/-! # The interval criterion from the Segal and identity-component tests -/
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
namespace Tile
open Repeat Axis
variable {i : Fin (m+1)} {t : Delta n 1} {u : Delta n m} {r : Nat}
variable {V : Part T} {u₀ : Hom (Prism m V.obj) Z} {b₀ : Hom (tensor m T) Z}

theorem evaluate_trivial (d : CSS.Complete Z) (s : Saturated Z) (m : Nat) :
    Trivial (ev Z m) := by
  rintro ⟨T,V⟩ _ a b h
  obtain ⟨w,r,l,z⟩ := extend d s (good_prism a) (base_eq h)
  let c := land (curry w) r.lands
  refine ⟨Rows.sample c,?_,?_⟩
  · apply Hom.ext
    intro p k x
    apply Subtype.ext
    refine Eq.trans ?_ (congrArg Subtype.val (app_eq (Rows.sampled a) x))
    refine Eq.trans ?_ (app_eq (abstracted ((Rows.realize a).comp (incl (part Z 1))))
      (p := key m) (k := k) (Delta.ident m,x))
    apply Hom.ext
    intro q j y
    exact l y.1 y.2.1.1 (V.obj.res (p := ()) () y.2.2 x)
  apply Hom.ext
  intro p k x
  exact (congrArg (fun v => w.app (p := key m) (k := k) (atTime 0 m,Delta.ident m,v))
    (T.ident x)).trans ((z (Delta.ident m) x).trans (app_eq (Rows.sampled b) x))

end Tile

theorem strings_fibrant (d : Fibrant Z) (m : Nat) : Fibrant (strings Z m) :=
  Closed.fibrant (V := part Z m) (fun {p _k _l} s x => closed Z (p := cons m p) s x)
    (d.exponential _)

theorem Saturated.intervals (s : Saturated Z) (d : CSS.Complete Z) : Intervals Z := by
  have k : Invertible (point Z (n := 1) 0) :=
    invertible_of_layers (strings_fibrant d.fibrant 1) d.fibrant
      (fun m => (Tile.evaluate_trivial d s m).invertible)
  apply k.cancel_right
  rw [point_embed]
  exact .id _

theorem Saturated.localization {C : Ordinary.Relative.{1,0}} (s : Saturated Z)
    (d : CSS.Complete Z) (h : Ids C) : Trivial (localizedPre h Z) :=
  completed h d (s.intervals d)

end MG

end
end WeakUnits.Rezk.Kan
