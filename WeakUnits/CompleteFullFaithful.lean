module
public import WeakUnits.HomotopyOnTuples
public import WeakUnits.LocalizationInvariance

@[expose] public section

/-! # Fully faithful maps of complete Segal spaces and fixed-endpoint mapping complexes -/

namespace WeakUnits.Rezk.Kan.MG
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
open Ordinary (Relative RelFun)
variable {C D E : Relative.{1,0}} {X Y Z : Space.{1} 1} {g : Hom X Y} {F : RelFun C D}

abbrev Object (X : Space.{1} 1) := X.pt (zero 1) 0

def endsOf (x y : Object X) : Tuple X 1 := fun i => if i.val = 0 then x else y

abbrev fixedHom (X : Space.{1} 1) (x y : Object X) := fibre X (endsOf x y)

theorem sent_ends (g : Hom X Y) (x y : Object X) :
    (fun i => g.app (endsOf x y i)) = endsOf (g.app x) (g.app y) := by
  funext i
  unfold endsOf
  by_cases c : i.val = 0 <;> simp only [c] <;> rfl

def onArrows (g : Hom X Y) (x y : Object X) :
    Hom (fixedHom X x y) (fixedHom Y (g.app x) (g.app y)) where
  app := fun {p k} t => ⟨g.app t.val,by
    intro i
    rw [← g.nat,t.property i,g.nat,congrFun (sent_ends g x y) i]⟩
  nat b s x := Subtype.ext (g.nat _ _ _)

theorem fixed_arrows (h : Fibrant X) (k : Fibrant Y) (d : Invertible g)
    (x y : Object X) : Invertible (onArrows g x y) := by
  suffices ∀ (a : Tuple Y 1) (e : (fun i => g.app (endsOf x y i)) = a)
      (w : Hom (fixedHom X x y) (fibre Y a)),
      (∀ {p k} (t : (fixedHom X x y).pt p k), (w.app t).val = g.app t.val) → Invertible w from
    this _ (sent_ends g x y) (onArrows g x y) (fun _ => rfl)
  rintro _ rfl w e
  have u : w = fibreNat g (endsOf x y) := Hom.ext fun t => Subtype.ext (e t)
  rw [u]
  exact TupleFrame.invertible_tuple h k d _

theorem arrows_kan (h : CSS.Complete X) (x y : Object X) : Fibrant (fixedHom X x y) :=
  TupleFrame.fibrant_tuple h.fibrant _

structure FullyFaithful (g : Hom X Y) : Prop where
  arrows : ∀ x y : Object X, Invertible (onArrows g x y)
  strings : ∀ {m} (a : Tuple X m), Invertible (fibreNat g a)

structure DK (g : Hom X Y) : Prop extends FullyFaithful g where
  objects : Function.Surjective (pcMap g (zero 1))

theorem dk (h : CSS.Complete X) (k : CSS.Complete Y) (d : Invertible g) : DK g :=
  ⟨⟨fixed_arrows h.fibrant k.fibrant d,fun a =>
    TupleFrame.invertible_tuple h.fibrant k.fibrant d a⟩,(d.classes _).2⟩

theorem via_presentations {i : Hom (ordinary C) X} {j : Hom (ordinary D) Y}
    (d : Equivalence F) (u : Presents i) (v : Presents j)
    (p : Homotopic (i.comp g) ((onOrdinary F).comp j)) : DK g :=
  dk u.complete v.complete (d.via u v p)

theorem on_completions (h : Ids C) (k : Ids D) (d : Equivalence F) :
    DK (CSS.induced F) :=
  via_presentations d (presents h) (presents k) (.refl _)

end
end WeakUnits.Rezk.Kan.MG
