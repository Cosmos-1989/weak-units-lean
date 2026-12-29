module
public import WeakUnits.StrictPrincipal

@[expose] public section

/-! # Least dimension by factorization through a strict globe -/
namespace WeakUnits.StrictTower.Description
open Theta Theta.Site Theta.Collapse
noncomputable section
variable {V : Cartesian} {n : Nat} (D : Description V n) {A B : V.Obj} {x y z : (theta n).Obj}

/-- A factorization by strict functors. No retraction or chosen
presentation of the intermediate cell is required. -/
def Through (a : V.Hom (D.shape x) A) (j : Nat) : Prop :=
  ∃ (f : V.Hom (D.shape x) (D.shape (disk n j))) (b : V.Hom (D.shape (disk n j)) A),
    V.mul f b = a

def HasDimension (a : V.Hom (D.shape x) A) (j : Nat) : Prop :=
  j ≤ n ∧ D.Through a j ∧ ∀ i, i ≤ n → D.Through a i → j ≤ i

theorem least_globe (a : V.Hom (D.shape x) A) (h : (Support.thetaSystem n).globe x) :
    D.HasDimension a (Dimension.degree (D.tests.nerve A) (x := x) a) := by
  obtain ⟨l,p,b,_,_,e⟩ := Dimension.through_globe (X := D.tests.nerve A) (x := x) a h
  refine ⟨l,⟨D.on p,b,e⟩,?_⟩
  rintro i hi ⟨f,c,d⟩
  obtain ⟨q,rfl⟩ := D.on_full f
  exact Dimension.least (X := D.tests.nerve A) a hi q c d

theorem has_dimension_iff (a : V.Hom (D.shape x) A) (h : (Support.thetaSystem n).globe x)
    (j : Nat) : D.HasDimension a j ↔ Dimension.degree (D.tests.nerve A) (x := x) a = j := by
  have l := D.least_globe a h
  refine ⟨fun t => Nat.le_antisymm (l.2.2 j t.1 t.2.1) (t.2.2 _ l.1 l.2.1),?_⟩
  rintro rfl
  exact l

/-- All generating globes of the source retain their dimension. -/
def OnGenerators (a : V.Hom (D.shape x) A) : Prop :=
  ∀ {g} (f : (theta n).hom g x), (Support.thetaSystem n).globe g →
    (Support.thetaSystem n).inert f →
    D.HasDimension (V.mul (D.on f) a) ((Support.thetaSystem n).size g)

theorem generators_iff (a : V.Hom (D.shape x) A) :
    D.OnGenerators a ↔ Dimension.OnGenerators (D.tests.nerve A) (z := x) a :=
  ⟨fun u _ f h k => (D.has_dimension_iff _ h _).mp (u f h k),
   fun u _ f h k => (D.has_dimension_iff _ h _).mpr (u f h k)⟩

theorem nondegenerate_iff (k : Dimension.Effective (D.tests.nerve A))
    (a : V.Hom (D.shape x) A) :
    D.OnGenerators a ↔ Nondegenerate (Support.thetaSystem n) (D.tests.nerve A) (x := x) a :=
  (D.generators_iff a).trans (k.check _)

theorem degree_iso {X Y : SetPre (theta n)} (e : SetIso X Y) (a : X.obj x) :
    Dimension.degree Y (e.to.app a) = Dimension.degree X a := by
  obtain ⟨z,p,b,s,d,t⟩ := decompose (S := Support.thetaSystem n) (X := X) a
  rw [Dimension.reduced s d t]
  exact Dimension.reduced s (Fibre.nd_image e b d)
    ((e.to.natural p b).symm.trans (congrArg e.to.app t))

theorem preserves_composites (k : Dimension.Effective (D.tests.nerve A))
    {a : V.Hom (D.shape x) A} (u : D.OnGenerators a)
    (f : V.Hom (D.shape y) (D.shape x)) (h : (Support.thetaSystem n).globe y)
    (j : Nat) : D.HasDimension (V.mul f a) j ↔ D.HasDimension f j := by
  obtain ⟨q,rfl⟩ := D.on_full f
  rw [D.has_dimension_iff _ h,D.has_dimension_iff _ h]
  have e := (k.composites _).mp ((D.generators_iff a).mp u) q h
  have m := (D.represented_on q).symm
  exact (congrArg (· = j) (e.trans (by
    rw [m]
    exact (degree_iso (D.represented x) q).symm))).to_iff

end
end WeakUnits.StrictTower.Description
