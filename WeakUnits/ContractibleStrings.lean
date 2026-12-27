module
public import WeakUnits.EquivalenceIntervals

@[expose] public section

/-! # From a single interval to arbitrary strings and the comparison of resolutions -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
namespace MG
variable {m n k l a b c : Nat} {p q r : Shape 1}
open Axis
variable {A : Space.{u} 1} {Z : Space.{w} 1}

def interpolate (t : Delta n 1) (x : Delta n m) : Delta n m where
  app i := if (t.app i).val = 0 then 0 else x.app i
  mono := by
    intro i j h
    have b := t.mono i j h
    have v := x.mono i j h
    have z : (0 : Fin (m+1)).val = 0 := rfl
    split <;> split <;> omega

def variation (Z : Space.{w} 1) (m) :
    Hom (prod (block hor 1) (prod (block hor m) (strings Z m))) Z :=
  let j : Hom (prod (block hor 1) (prod (block hor m) (strings Z m)))
      (prod (block hor m) (strings Z m)) :=
    ⟨fun x => (interpolate x.1 x.2.1,x.2.2),fun _ _ _ => rfl⟩
  j.comp (uncurry (incl (part Z m)))

theorem variable_path (h : Intervals Z) (m) :
    Homotopic (endAt (variation Z m) 0) (endAt (variation Z m) 1) := by
  apply change h
  intro x d
  have k := x.2.property (interpolate d ((Delta.drop 1).comp x.1)) 0 0
  unfold means at k
  have e : Delta.point (0 : Fin 1) = Delta.ident 0 := Delta.ext fun _ => by omega
  erw [e] at k
  exact k

theorem abstract_path {U : Space.{v} 1} {f g : Hom (prod A U) Z} (h : Homotopic f g) :
    Homotopic (curry f) (curry g) := by
  induction h with
  | edge m => exact .edge (curry ((unswap A U).comp m))
  | refl => exact .refl _
  | symm _ e => exact e.symm
  | trans _ _ e k => exact e.trans k

theorem all_strings (h : Intervals Z) (m : Nat) : Invertible (embed Z m) := by
  refine ⟨point Z 0,?_,?_⟩
  · rw [point_embed]
    exact .refl _
  have c : Closed (part Z m) := fun s x => closed Z s (p := cons m _) x
  apply c.reflect
  have a : curry (endAt (variation Z m) 1) = incl (part Z m) :=
    abstracted (incl (part Z m))
  have b : curry (endAt (variation Z m) 0) =
      ((point Z 0).comp (embed Z m)).comp (incl (part Z m)) := by
    refine Eq.trans ?_ (abstracted _)
    apply congrArg curry
    apply Hom.ext
    intro p k x
    exact (Z.ident _).symm
  have e := abstract_path (variable_path h m).symm
  rw [a,b] at e
  exact e

theorem resolution_equivalence {Z : Space.{1} 1} (d : Fibrant Z) (h : Intervals Z) :
    ∃ f : Hom (resolution ver Z) (horizontal Z), (insert ver Z).comp f = constant Z ∧ Invertible f :=
  bridge (mono ver Z) (fun _ => d) (fibrant ver d) (horizontal_fibrant d) (vertical Z)
    (all_strings h)

end MG

end
end WeakUnits.Rezk.Kan
