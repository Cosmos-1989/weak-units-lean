module
public import WeakUnits.Total
public import WeakUnits.JoinRanks
public import WeakUnits.ProperTest

@[expose] public section

/-!
# From a description of the proper subdivisions to a Segal lifting test

The input is a description of nondegenerate nonglobular presentations
of each new principal arrow and of their refinements. Neither degenerate
presentations nor the categories of factorizations of sections occur in
the input. The inverse rank is computed from a finite order.
-/
namespace WeakUnits.Theta
open Site Collapse
open CutMaps (Thin)
variable {n : Nat} {X : SetPre (theta n)} {A : Part X}
    {r : X.obj (topGlobe n).obj} {I : Thin}

/-- Object and arrow data of an identification with a thin diagram.
The last condition tests the labels only on individual globular cells. -/
structure Subdivisions (A : Part X) (r : X.obj (topGlobe n).obj) (I : Thin) where
  src : I.Obj → (theta n).Obj
  label : ∀ i, X.obj (src i)
  over : ∀ i, total (X := X) (label i) = r
  proper : ∀ i, ¬ (Support.thetaSystem n).globe (src i)
  nd : ∀ i, Nondegenerate (Support.thetaSystem n) X (label i)
  cover : ∀ {x} (s : X.obj x), ¬ A.has s → total (X := X) s = r →
    Nondegenerate (Support.thetaSystem n) X s → ¬ (Support.thetaSystem n).globe x →
      ∃ i, (⟨src i,label i⟩ : Σ y, X.obj y) = ⟨x,s⟩
  refines : ∀ i j, I.le i j ↔ ∃ d, X.res d (label j) = label i
  unique : ∀ i j (d e : (theta n).hom (src i) (src j)),
    X.res d (label j) = label i → X.res e (label j) = label i → d = e
  cells : ∀ i {g} (f : (theta n).hom g (src i)), (Support.thetaSystem n).globe g →
    Nondegenerate (Support.thetaSystem n) (yo (src i)) f →
      Nondegenerate (Support.thetaSystem n) X (X.res f (label i))

namespace Subdivisions
variable (D : Subdivisions A r I) (W : Weights A) (new : ¬ A.has r)

include new in
theorem fresh (i : I.Obj) : W.principal.over r (D.label i) := by
  refine ⟨fun h => new ?_,D.over i⟩
  rw [← D.over i]
  exact A.stable _ h

include new in
theorem thin (j : I.Obj) {x} (s : X.obj x) (out : W.principal.over r s)
    (nd : Nondegenerate (Support.thetaSystem n) X s)
    (f g : (theta n).hom x (D.src j))
    (e : X.res f (D.label j) = s) (k : X.res g (D.label j) = s) : f = g := by
  by_cases h : (Support.thetaSystem n).globe x
  · have a (d : (theta n).hom x (D.src j)) (p : X.res d (D.label j) = s) :
        (Support.thetaSystem n).active d := by
      apply Classical.byContradiction
      intro u
      have l := (W.principal.boundary _ (D.fresh W new j) (D.nd j) d).2 u
      exact (W.principal.fresh _).2 (show W.principal.over r (X.res d (D.label j)) from
        p.symm ▸ out) l
    exact thetaGlobeActiveEq n h (a _ e) (a _ k)
  obtain ⟨i,eq⟩ := D.cover s out.1 out.2 nd h
  cases eq
  exact D.unique i j f g e k

noncomputable def presentation (new : ¬ A.has r) (ord : Join.FiniteOrder I) :
    Presentation (Support.thetaSystem n) (W.principal.grading.old r) I where
  rank := ord.rank
  depth := ord.depth
  bound := ord.bound
  order := ord.order
  src := D.src
  label i := W.principal.lift _ (D.fresh W new i)
  nonglobe := D.proper
  preserves i {_} f h := (W.principal.nd _).2 ((theta_preserves n _).2 (D.cells i) f h)
  boundary i {_} f := W.principal.boundary _ (D.fresh W new i) (D.nd i) f
  refines i j := (D.refines i j).trans ⟨fun ⟨d,h⟩ => ⟨d,Subtype.ext h⟩,
    fun ⟨d,h⟩ => ⟨d,congrArg Subtype.val h⟩⟩
  thin i {_} b nd out f g e k := D.thin W new i b.val ((W.principal.fresh b).1 out)
    ((W.principal.nd b).1 nd) f g (congrArg Subtype.val e) (congrArg Subtype.val k)
  cover := by
    intro x b nd out h
    have z := (W.principal.fresh b).1 out
    obtain ⟨i,eq⟩ := D.cover b.val z.1 z.2 ((W.principal.nd b).1 nd) h
    rcases b with ⟨s,hb⟩
    change (⟨_,_⟩ : Σ y, X.obj y) = ⟨x,s⟩ at eq
    cases eq
    exact ⟨i,rfl⟩
  initial := by
    intro x b nd out g i
    obtain ⟨d,e⟩ := W.initial b.val (D.label i) ((W.principal.nd b).1 nd)
      ((W.principal.fresh b).1 out) g (D.fresh W new i)
    exact ⟨d,Subtype.ext e⟩

end Subdivisions
end WeakUnits.Theta
