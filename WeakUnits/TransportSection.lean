module
public import WeakUnits.MappingPathLifts
public import WeakUnits.VerticalLifting
public import WeakUnits.VerticalInclusion
public import WeakUnits.AnchorLifting

@[expose] public section

/-! # Transporting a section of a fibration along an equivalence of Kan complexes -/
namespace WeakUnits.Pasting.Arc
variable {X Y A B : Simp} {p : Map X Y} {u : Map A B}

theorem map_rel (a : Map A X) (b : Map B Y) (h : a.thenMap p = u.thenMap b)
    {x y : A.obj 0} (r : Rel u x y) : Rel p (a.app x) (a.app y) := by
  refine Components.Path.map (G := graph u) (H := graph p) a.app ?_ r
  rintro _ _ ⟨t,rfl,rfl,z,k⟩
  refine ⟨a.app t,(natural a t 0).symm,(natural a t 1).symm,b.app z,?_⟩
  exact (congrArg (fun q : Map A Y => q.app t) h).trans
    ((congrArg b.app k).trans (b.natural _ _))

open MappingPath
/-- The section over B agrees on A up to paths in the actual fibres.
    The map from A to B need not be monic. -/
theorem transport_section (l : KanObject A) (k : KanObject B) (e : HEquiv u)
    (r : KanFibration p) (a : Map A X) (b : Map B Y)
    (h : a.thenMap p = u.thenMap b) :
    ∃ d : Map B X, d.thenMap p = b ∧ ∀ x, Rel p (d.app (u.app x)) (a.app x) := by
  have m : ∀ n, Function.Injective (@(sectionMap u).app n) :=
    fun _ _ _ z => congrArg (first u).app z
  have i : HEquiv (sectionMap u) := HEquiv.cancel_right (.of_trivial (trivial u k))
    (show HEquiv (identity A) from ⟨identity A,.refl _,.refl _⟩)
  have q : a.thenMap p = (sectionMap u).thenMap ((last u).thenMap b) :=
    h.trans (congrArg (fun f : Map A B => f.thenMap b) (factored u).symm)
  obtain ⟨t,v,s⟩ := r.lift_monic m (i.vertical m) a _ q
  have kt : TrivialFibration (last u) := end_trivial l k e
  obtain ⟨w,j⟩ := kt.lift_map (identity B)
  refine ⟨w.thenMap t,?_,fun x => ?_⟩
  · exact (congrArg (fun f => w.thenMap f) s).trans
      (congrArg (fun f : Map B B => f.thenMap b) j)
  have eq : (last u).app (w.app (u.app x)) = (last u).app ((sectionMap u).app x) :=
    (congrArg (fun f : Map B B => f.app (u.app x)) j).trans
      (congrArg (fun f : Map A B => f.app x) (factored u).symm)
  exact (map_rel t b s (same_fibre kt eq)).trans
    (.of_eq (congrArg (fun f : Map A X => f.app x) v))

end WeakUnits.Pasting.Arc
