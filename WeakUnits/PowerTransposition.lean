module
public import WeakUnits.VerticalInverses

@[expose] public section

/-! # Transpose lifting squares in cartesian powers -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {A : Space.{u} n} {B : Space.{v} n} {C : Space.{w} n} {D : Space.{z} n}
    {f : Hom A B} {g : Hom B C}

def flip (A : Space.{u} n) (B : Space.{v} n) : Hom (prod A B) (prod B A) :=
  ⟨fun x => (x.2,x.1),fun _ _ _ => rfl⟩

def transpose (a : Hom B (power A C)) : Hom A (power B C) :=
  curry ((flip _ _).comp (uncurry a))

theorem twice (a : Hom B (power A C)) : transpose (transpose a) = a := by
  unfold transpose
  rw [applied]
  exact abstracted a

theorem transpose_pre (a : Hom B (power A C)) (t : Hom D A) :
    transpose (a.comp (pre t C)) = t.comp (transpose a) := by
  apply Hom.ext
  intro p k x
  apply Hom.ext
  intro q l y
  exact congrArg (fun v => (uncurry a).app (v,y.1)) (t.nat y.2.1 y.2.2 x)

theorem transpose_comp (a : Hom B (power A C)) (t : Hom D B) :
    transpose (t.comp a) = (transpose a).comp (pre t C) := rfl

theorem transpose_lift {i : Hom A B} {j : Hom C D} {E : Space n}
    (h : Tree.Orthogonal i (pre j E)) : Tree.Orthogonal j (pre i E) := by
  intro a b e
  have l : (transpose b).comp (pre j E) = i.comp (transpose a) := by
    rw [← transpose_comp,← e,transpose_pre]
  obtain ⟨v,p,q⟩ := h _ _ l
  exact ⟨transpose v,by rw [← transpose_pre,q,twice],by rw [← transpose_comp,p,twice]⟩

theorem Anodyne.power_lift {Z : Space.{1} n} (h : Anodyne f) (k : Fibrant Z) :
    Trivial (pre f Z) :=
  fun t _ => transpose_lift (h (k.pre t.face))

theorem Anodyne.mapping {X Y Z : Space.{1} n} {f : Hom X Y}
    (h : Anodyne f) (k : Fibrant Z) : Invertible (pre f Z) :=
  (h.power_lift k).invertible

theorem mapping {X Y Z : Space.{1} n} {f : Hom X Y} (d : Trivial (compare f))
    (k : Fibrant Z) : Invertible (pre f Z) := by
  have t : Invertible ((pre (eta Y) Z).comp (pre f Z)) :=
    (d.invertible.before Z).comp (Anodyne.mapping (enter_anodyne f) k)
  exact (Anodyne.mapping (eta_anodyne Y) k).cancel_left t

end
end WeakUnits.Rezk.Kan
