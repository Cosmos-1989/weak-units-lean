module
public import WeakUnits.SmallTargetPrinciple
public import WeakUnits.TupleFrame
public import WeakUnits.LayerwiseResolution

@[expose] public section

/-! # Relative extension along levelwise homotopy equivalences of small diagrams -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer
open Classical
noncomputable section
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
  {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {f : Hom X Y}

open TupleFrame (leave enlarge largePart)

theorem up_fibrant {A : Space.{0} n} (h : Fibrant A) : Fibrant (enlarge A) := by
  rintro _ ⟨T,U,i,rfl⟩ a b _
  obtain ⟨g,e⟩ := h.tube U i (a.comp (leave A))
  exact ⟨g.comp (TupleFrame.enter A),congrArg (fun v => Hom.comp v (TupleFrame.enter A)) e,Hom.ext fun _ => rfl⟩

theorem up_invertible (A : Space.{0} n) : Invertible (TupleFrame.enter A) :=
  ⟨leave A,.refl _,.refl _⟩

theorem small_layerwise {A D Z : Space.{0} (n+1)} {i : Hom A D} (m : Mono i)
    (d : ∀ a, Invertible (Rows.level i a)) (h : Fibrant Z) (f : Hom A Z) :
    ∃ g : Hom D Z, i.comp g = f := by
  let U := largePart (range i)
  let j : Hom A U.obj :=
    ⟨fun x => ⟨⟨i.app x⟩,x,rfl⟩,fun b s x => Subtype.ext (congrArg ULift.up (i.nat b s x))⟩
  let t : Hom U.obj (range i).obj :=
    ⟨fun x => ⟨x.val.down,x.property⟩,fun _ _ _ => rfl⟩
  let r := t.comp m.decode
  have l : j.comp r = Hom.id A := Hom.ext fun x => m.origin x
  have k : r.comp j = Hom.id U.obj := Hom.ext fun x =>
    Subtype.ext (congrArg ULift.up (app_eq m.onto (t.app x)))
  have v : Invertible j := ⟨r,by rw [l]; exact .refl _,by rw [k]; exact .refl _⟩
  have a : ∀ b, Invertible (Rows.level (incl U) b) := fun b =>
    (Rows.inverse v b).cancel_left ((d b).comp (Rows.inverse (up_invertible D) b))
  obtain ⟨w,e⟩ := layerwise_extend U a (up_fibrant h) ((r.comp f).comp (TupleFrame.enter Z))
  exact ⟨((TupleFrame.enter D).comp w).comp (leave Z),Hom.ext fun x =>
    (congrArg (leave Z).app (app_eq e (j.app x))).trans (congrArg f.app (app_eq l x))⟩

end
end WeakUnits.Rezk.Kan.Basis
