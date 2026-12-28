module
public import WeakUnits.SmallPairs

@[expose] public section

/-! # Testing a small Segal localization map on small complete targets suffices -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer
open Classical
noncomputable section
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
  {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {f : Hom X Y}
variable {A D : Space.{0} 1} {S T : Space.{0} 0} {Z : Space.{u} 1}

def Universal (i : Hom A D) : Prop :=
  ∀ V : Space.{0} 1, Complete V → Trivial (Kan.restrict i V)

theorem Universal.trivial {i : Hom A D} (h : Universal i) (c : Complete Z) :
    Trivial (Kan.restrict i Z) := by
  intro t _ a b e
  obtain ⟨V,d,x,y,m,k,l,r⟩ := c.pair a b
  have square : x.comp (Kan.restrict i V) = (incl t.face).comp y := by
    apply cancel (push_mono m A)
    exact (congrArg (fun u => u.comp (Kan.restrict i Z)) l).trans
      (e.trans (congrArg (Hom.comp (incl t.face)) r.symm))
  obtain ⟨z,s,q⟩ := h V k t True.intro x y square
  exact ⟨z.comp (push D d),(congrArg (fun u => u.comp (push D d)) s).trans l,
    (congrArg (fun u => u.comp (push A d)) q).trans r⟩

theorem Universal.large {i : Hom A D} (h : Universal i) {V : Space.{1} 1}
    (k : CSS.Complete V) : Trivial (Kan.restrict i V) :=
  h.trivial ((Basis.large V).mp k)

end
end WeakUnits.Rezk.Kan.Basis
