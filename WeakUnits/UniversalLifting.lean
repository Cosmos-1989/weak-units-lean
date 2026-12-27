module
public import WeakUnits.CoherentInversion

@[expose] public section

/-! # The localization property expressed by strict relative extensions -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
namespace Universal
open CSS (row spine walking origin)
variable {A B : Space.{u} 1} {D : Space.{v} 1} {Z : Space.{1} 1}
    {T : Space.{0} 0} {C : Ordinary.Relative.{1,0}}

def Along {A : Space.{1} 1} (i : Hom (ordinary C) A)
    (U : Part T) (a : Hom (Param A U.obj) Z) (b : Hom (Param (ordinary C) T) Z) :=
  ∃ w : Hom (Param A T) Z, (face A U).comp w = a ∧ (tensorMap i T).comp w = b

theorem grid_lifting (h : Ids C) (d : Target Z) (U : Part T)
    (a : Hom (Param (nerve C) U.obj) Z) (b : Hom (Param (ordinary C) T) Z)
    (e : (tensorMap (includeNerve h) U.obj).comp a = (face _ U).comp b) :
    Along (includeNerve h) U a b ↔ Valid b := by
  have z := target.mp d
  constructor
  · rintro ⟨w,_,rfl⟩
    exact valid z (fun _ => image h) w
  intro t
  let g := land (enclose b) (lands z b t)
  have k : (enclose a).comp (restriction h Z) = (incl U).comp g :=
    Hom.ext fun x => Subtype.ext (app_eq (congrArg enclose e) x)
  obtain ⟨w,l,r⟩ := relative h z ⟨T,U⟩ trivial _ _ k
  have u : w.comp (restrict (includeNerve h) Z) = enclose b :=
    congrArg (fun f => Hom.comp f (incl (selected (marks C) Z))) r
  exact ⟨unpack w,(congrArg unpack l).trans (unpack_enclose _),
    (congrArg unpack u).trans (unpack_enclose _)⟩

theorem reflected_lifting {A : Space.{1} 1} (j : Hom (nerve C) A) (p : Extension j Z)
    (h : Ids C) (d : Target Z) (U : Part T)
    (a : Hom (Param A U.obj) Z) (b : Hom (Param (ordinary C) T) Z)
    (e : (tensorMap ((includeNerve h).comp j) U.obj).comp a = (face _ U).comp b) :
    Along ((includeNerve h).comp j) U a b ↔ Valid b := by
  constructor
  · rintro ⟨w,_,rfl⟩
    exact valid (target.mp d) (fun _ t => (image h t).map j) w
  intro t
  obtain ⟨u,l,r⟩ := (grid_lifting h d U ((tensorMap j U.obj).comp a) b e).mpr t
  obtain ⟨w,k,q⟩ := p U a u l.symm
  exact ⟨w,k,(congrArg (Hom.comp (tensorMap (includeNerve h) T)) q).trans r⟩

end Universal

end MG

end
end WeakUnits.Rezk.Kan
