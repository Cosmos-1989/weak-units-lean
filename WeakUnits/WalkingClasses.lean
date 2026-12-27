module
public import WeakUnits.WalkingPath

@[expose] public section

/-! # The walking isomorphism parameter survives passage to components -/

namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape 1}
namespace WalkingPath
open CSS (walking)
open Rows (act)
variable {X Y : Space.{1} 1} {T : Space.{1} 0} {a : Tuple X m} {d : Delta n m}

abbrev Mark (p : Shape 1) := Fin (p.1+1) → Fin 2

def decorate (c : Mark p) (t : (H X).pt p k) : (H (prod walking X)).pt p k :=
  ⟨(c,t.val),by
    intro q l a b h s r
    exact Prod.ext (congrArg (fun d => c ∘ Delta.app d) h.1)
      (t.property a b h s r)⟩

def mark (X : Space.{1} 1) (c : Mark p) : Pc (H X) p → Pc (H (prod walking X)) p :=
  Quotient.lift (fun x => cls _ (decorate c x)) (by
    intro x y h
    apply Quotient.sound
    apply WeakUnits.Components.Path.map (fun x => decorate c x) _ h
    rintro _ _ ⟨t,rfl,rfl⟩
    exact ⟨decorate c t,rfl,rfl⟩)

theorem mark_res (c : Mark q) (b : Op p q) (x : Pc (H X) q) :
    mark X (p := p) (c ∘ b.1.app) (pcRes (H X) b x) =
      pcRes (H (prod walking X)) b (mark X c x) :=
  Quotient.inductionOn x fun _ => rfl

theorem mark_constant (i : Fin 2) (x : Pc (H X) p) :
    mark X (p := p) (fun _ => i) x = pcMap (mapH (atBit X i)) p x :=
  Quotient.inductionOn x fun _ => rfl

end WalkingPath
end
end WeakUnits.Rezk.Kan.MG
