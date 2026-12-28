module
public import WeakUnits.SmallClosureImage
public import WeakUnits.MonicExtensions

@[expose] public section

/-! # Small submodels closed under a prescribed family of lifting operations -/

namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer
open Classical
noncomputable section
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
  {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {f : Hom X Y}
variable {I : Type} {A : Space.{0} n} {J : I → Test n}
  {g : Hom A X} {h : ∀ i, Extends (J i).face X}

theorem cancel (d : Mono f) {a b : Hom B X} (e : a.comp f = b.comp f) : a = b :=
  Hom.ext fun x => d _ _ (app_eq e x)

theorem descend (d : Mono f) (a : Hom B Y)
    (e : ∀ {p k} (x : B.pt p k), ∃ y, f.app y = a.app x) : ∃ b : Hom B X, b.comp f = a := by
  let v : Hom B (range f).obj :=
    ⟨fun x => ⟨a.app x,e x⟩,fun i s x => Subtype.ext (a.nat i s x)⟩
  exact ⟨v.comp d.decode,congrArg (Hom.comp v) d.onto⟩

namespace Closure
variable (g : Hom A X) (h : ∀ i, Extends (J i).face X)

theorem closed (i : I) : Extends (J i).face (model g h) := by
  intro v
  let input := fun q l (y : (J i).face.obj.pt q l) => (codes g h (v.app y)).choose
  let a := v.comp (inclusion g h)
  have e : ∀ {q l} (y : (J i).face.obj.pt q l), Evaluates g h (input q l y) (a.app y) :=
    fun y => (codes g h (v.app y)).choose_spec
  obtain ⟨w,r⟩ := descend (mono g h) (h i a).choose
    (fun x => covers g h (.cell i input a e x))
  exact ⟨w,cancel (mono g h)
    ((congrArg (Hom.comp (incl (J i).face)) r).trans (h i a).choose_spec)⟩

theorem factor (h : ∀ i, Extends (J i).face X) : ∃ (S : Space.{0} n) (d : Hom S X) (v : Hom A S),
    Mono d ∧ v.comp d = g ∧ ∀ i, Extends (J i).face S := by
  obtain ⟨v,e⟩ := descend (mono g h) g (fun x => covers g h (.seed x))
  exact ⟨_,_,v,mono g h,e,closed g h⟩
end Closure

theorem Complete.factor {U : Space.{0} 1} {Z : Space.{u} 1} (d : Complete Z)
    (a : Hom U Z) : ∃ (S : Space.{0} 1) (v : Hom S Z) (b : Hom U S),
    Mono v ∧ b.comp v = a ∧ Complete S := by
  obtain ⟨S,v,b,m,e,c⟩ := Closure.factor a ((complete_iff Z).mp d)
  exact ⟨S,v,b,m,e,(complete_iff S).mpr c⟩

end
end WeakUnits.Rezk.Kan.Basis
