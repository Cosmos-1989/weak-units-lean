module
public import WeakUnits.PreparedFibreModels
public import WeakUnits.FamilyDescent

@[expose] public section

/-! # Restricting completed tuple fibres and their input vertices simultaneously -/
namespace WeakUnits.Rezk.Kan.Basis
open Tamsamani Transfer
open Classical
noncomputable section
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
  {X : Space.{u} n} {Y : Space.{v} n} {B : Space.{w} n} {f : Hom X Y}

variable {A D : Space.{0} 1} {T Z : Space.{1} 1}
open TupleFrame (enlarge leave)


open Line (Prepared present tipsIn tipsOut line)
open Theta.Positive.Unital.Change (tips)

namespace Stage

def points (a : Tuple T m) : Family T := ⟨Fin (m+1),fun _ => zero 1,fun _ => 0,a⟩

theorem read_points {a : Tuple T m} {j : Hom A T} (h : (points a).In (range j)) :
    ∃ b : Tuple A m, (fun i => j.app (b i)) = a :=
  ⟨fun i => (h i).choose,funext fun i => (h i).choose_spec⟩

theorem support_family (d : Family (CSS.completion T)) :
    ∃ w : Family T, ∀ S : Part T, w.In S → d.In (range (inj S)) := by
  let l (i : d.I) := Tree.support _ (d.val i).property
  refine ⟨Family.join fun i => (l i).choose,?_⟩
  intro S h i
  exact ⟨⟨(d.val i).val,(l i).choose_spec S (Family.part h i)⟩,rfl⟩

abbrev sent (a : Tuple T m) : Tuple (CSS.completion T) m := fun i => (CSS.unit T).app (a i)

def forgetPins {a : Tuple T m} (d : Family (fibre (CSS.completion T) (sent a))) :
    Family (CSS.completion T) :=
  ⟨d.I,fun i => cons m (d.shape i),d.degree,fun i => (d.val i).val⟩

theorem supported {a : Tuple A m} {j : Hom A T}
    {d : Family (fibre (CSS.completion T) (sent (fun i => j.app (a i))))}
    (r : (forgetPins d).In (range (inj (range j)))) :
    d.In (range (fibreNat (inj (range j)) (fun i => (seed j).app (a i)))) :=
  fun i => (mono (range j)).tuple_range (a := fun k => (seed j).app (a k))
    (p := d.shape i) (k := d.degree i) (d.val i) (r i)

end Stage

def Exhausted (T : Space.{1} 1) : Prop :=
  ∀ d : Family T, ∃ (A : Space.{0} 1) (j : Hom A T), FullModel j ∧ d.In (range j)

end
end WeakUnits.Rezk.Kan.Basis
