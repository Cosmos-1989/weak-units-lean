module
public import WeakUnits.VerticalParameters

@[expose] public section

/-! # Mapping simplicial sets and their vertical lifting criterion -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {C : Space.{w} n} {D : Space.{z} n}
    {f : Hom A B} {g : Hom B C}

def MapSpace (A : Space.{u} n) (B : Space.{v} n) : Space.{max u v} 0 :=
  atZero (power A B)

def restrict (f : Hom A B) (C : Space.{w} n) :
    Hom (MapSpace B C) (MapSpace A C) :=
  zeroMap (pre f C)

theorem Homotopic.zero {h : Hom A B} (e : Homotopic f h) :
    Homotopic (zeroMap f) (zeroMap h) := by
  induction e with
  | edge m => exact .edge (A := atZero A) (zeroMap m)
  | refl => exact .refl _
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

theorem Invertible.zero (d : Invertible f) : Invertible (zeroMap f) := by
  obtain ⟨s,l,r⟩ := d
  exact ⟨zeroMap s,l.zero,r.zero⟩

theorem invertible_restrict {X Y Z : Space.{1} n} {f : Hom X Y}
    (d : Trivial (compare f)) (k : Fibrant Z) : Invertible (restrict f Z) :=
  (mapping d k).zero

theorem restrict_criterion (f : Hom A B) (C : Space.{w} n) :
    Trivial (restrict f C) ↔ ∀ {T : Space.{0} 0} (V : Part T),
      Tree.Orthogonal f (pre (incl (side n V)) C) := by
  constructor
  · intro d T V
    exact transpose_lift (lift_side (f := pre f C) (d ⟨T,V⟩ trivial))
  exact fun h t _ => side_lift (transpose_lift (h t.face))

theorem box_of_lift {U : Part A} {V : Part B} (d : Lift V (pre (incl U) C)) :
    Extends (box U V) C := by
  intro a
  let u : Hom (prod U.obj B) (box U V).obj :=
    ⟨fun x => ⟨(x.1.val,x.2),.inl x.1.property⟩,fun _ _ _ => rfl⟩
  let v : Hom (prod A V.obj) (box U V).obj :=
    ⟨fun x => ⟨(x.1,x.2.val),.inr x.2.property⟩,fun _ _ _ => rfl⟩
  have sq : (curry (v.comp a)).comp (pre (incl U) C) =
      (incl V).comp (curry (u.comp a)) := rfl
  obtain ⟨t,l,r⟩ := d _ _ sq
  refine ⟨uncurry t,Hom.ext ?_⟩
  rintro p k ⟨⟨x,y⟩,h⟩
  change U.has x ∨ V.has y at h
  rcases h with h|h
  · exact (app_eq (congrArg uncurry r) (⟨x,h⟩,y)).trans (app_eq (applied (u.comp a)) _)
  exact (app_eq (congrArg uncurry l) (x,⟨y,h⟩)).trans (app_eq (applied (v.comp a)) _)

theorem restrict_box {U : Part A} :
    Trivial (restrict (incl U) C) ↔ ∀ {T : Space.{0} 0} (V : Part T),
      Extends (box (side n V) U) C :=
  (restrict_criterion _ _).trans ⟨fun d {_} V => box_of_lift (d V),fun d {_} V => box_lift (d V)⟩

end
end WeakUnits.Rezk.Kan
