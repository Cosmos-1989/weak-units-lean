module
public import WeakUnits.BoundedPresentations
public import WeakUnits.SupportClosure

@[expose] public section

/-! # The reachable trees are exactly the trees on the bounded subobjects -/
namespace WeakUnits.Theta
open Site SmallObject
open Pasting (Simp Map Arrow HEquiv Homotopy Homotopic KanObject)
noncomputable section
open Classical
variable {C : Cat} {X Y Z T : Pre C} {x y : C.Obj} {n m : Nat}
    {I : Type} {J : I → Test C} {i : I}
namespace Bounded
open Pasting.Restriction
variable {A B : Pre C} {b : Bool}
namespace Data
variable (d : Data J A B X Y)
theorem tree_image (r : Raw J (d.code b).obj x n) :
    d.Reach b (Raw.map (d.incl b) r) := by
  induction r with
  | old t => exact d.included t
  | add i a t h ih =>
    exact d.node (a := Raw.change (d.incl b) a) (fun u => ih u) t h

theorem preimage {r : Raw J (pairObj X Y b) x n} (k : d.Reach b r) :
    ∃ v, Raw.map (d.incl b) v = r := by
  induction r with
  | old t =>
    obtain ⟨v,e⟩ := d.include_value (v := t) k
    exact ⟨.old v,congrArg Raw.old e⟩
  | add i a t h ih =>
    have p {y m} (u : ((J i).src.obj y).obj m) :=
      ih u (d.branch k u)
    let c : Raw.Input J (d.code b).obj i := fun u => (p u).choose
    refine ⟨.add i c t h,?_⟩
    have e : (fun {y m} (u : ((J i).src.obj y).obj m) => Raw.map (d.incl b) (c u)) = @a := by
      funext y m u
      exact (p u).choose_spec
    exact congrArg (fun v : Raw.Input J _ i => Raw.add i v t h) e

abbrev emb (b : Bool) := SmallObject.map J (d.incl b)

theorem reflect_tree {r : ((free J (pairObj X Y b)).obj x).obj n} (k : d.Reach b r.val) :
    ∃ v, ((d.emb b).val x).app v = r := by
  obtain ⟨v,e⟩ := d.preimage k
  have g := Raw.reflect_good (d.monic b) (s := v) (Eq.mpr (congrArg Raw.Good e) r.property)
  exact ⟨⟨v,g⟩,Subtype.ext e⟩

theorem preserved (t : ((free J (d.code b).obj).obj x).obj n) :
    d.Reach b ((((d.emb b).val x).app t).val) :=
  d.tree_image t.val

end Data
end Bounded
end
end WeakUnits.Theta
