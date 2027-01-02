module
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.CategoryTheory.Join.Basic
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

/-! # The join comparison for a punctured diagram of subdivisions

After deleting the global initial object the exceptional fibre is a preorder A.
The other fibres lie over a finite poset B and have least elements. The transition
maps need only be monotone. The comparison collapses each ordinary fibre to its
base point and retains every point of A.
-/
namespace WeakUnits.Geometry.Subdivision.SpaceTest
open CategoryTheory
noncomputable section

variable {A B : Type} [Preorder A] [PartialOrder B] {F : B → Type} [∀ b, Preorder (F b)]

/-- The restriction of a diagram with an extra initial base object.
The maps from the exceptional fibre are the components of a cone. -/
structure Punctured (A B : Type) [Preorder A] [PartialOrder B]
    (F : B → Type) [∀ b, Preorder (F b)] where
  cone : ∀ b, A →o F b
  change : ∀ {b c : B}, b ≤ c → F b →o F c
  unit : ∀ (b : B) (x : F b), change le_rfl x = x
  compose : ∀ {b c d : B} (h : b ≤ c) (k : c ≤ d) (x : F b),
    change k (change h x) = change (h.trans k) x
  compatible : ∀ {b c : B} (h : b ≤ c) (x : A), change h (cone b x) = cone c x
  initial : ∀ b, F b
  least : ∀ b (x : F b), initial b ≤ x

variable (D : Punctured A B F)

/-- Objects of the Grothendieck construction after deleting the globe. -/
def Total (_ : Punctured A B F) := A ⊕ (Σ b, F b)

/-- An arrow between ordinary fibres is an inequality after base change. -/
def over : Total D → Total D → Prop
  | .inl x, .inl y => x ≤ y
  | .inl x, .inr ⟨b,y⟩ => D.cone b x ≤ y
  | .inr _, .inl _ => False
  | .inr ⟨b,x⟩, .inr ⟨c,y⟩ => ∃ h : b ≤ c, D.change h x ≤ y

instance : Preorder (Total D) where
  le := over D
  le_refl := by
    rintro (x | ⟨b,x⟩)
    · exact le_rfl
    exact ⟨le_rfl, (D.unit b x).le⟩
  le_trans := by
    rintro (x | ⟨a,x⟩) (y | ⟨b,y⟩) (z | ⟨c,z⟩) h k <;> simp only [over] at *
    · exact le_trans h k
    · exact ((D.cone c).monotone h).trans k
    · obtain ⟨v,k⟩ := k
      exact (D.compatible v x).symm.le.trans (((D.change v).monotone h).trans k)
    · obtain ⟨u,h⟩ := h
      obtain ⟨v,k⟩ := k
      exact ⟨u.trans v, (D.compose u v x).symm.le.trans (((D.change v).monotone h).trans k)⟩

theorem join_thin {x y : CategoryTheory.Join A B} (u v : x ⟶ y) : u = v := by
  cases x <;> cases y
  · exact Subsingleton.elim (α := ULift (_ ⟶ _)) u v
  · exact Subsingleton.elim u v
  · exact (CategoryTheory.Join.false_of_right_to_left u).elim
  · exact Subsingleton.elim (α := ULift (_ ⟶ _)) u v

/-- Forget the chosen chain in each ordinary fibre. -/
def projection : Total D ⥤ CategoryTheory.Join A B where
  obj x := Sum.elim CategoryTheory.Join.left (fun y => CategoryTheory.Join.right y.1) x
  map {x y} f := by
    rcases x with x | ⟨a,x⟩ <;> rcases y with y | ⟨b,y⟩
    · exact ULift.up (homOfLE (leOfHom f))
    · exact PUnit.unit
    · exact False.elim (leOfHom f)
    · exact ULift.up (homOfLE (Exists.choose (leOfHom f)))
  map_id _ := join_thin _ _
  map_comp _ _ := join_thin _ _

/-- The comparison on realizations of ordinary nerves is a homotopy equivalence.
If one factor is empty then the target is homeomorphic to the remaining factor. -/
theorem punctured_join [Finite B] :
    (∃ e : ContinuousMap.HomotopyEquiv
      (SSet.toTop.obj (CategoryTheory.nerve (Total D)))
      (SSet.toTop.obj (CategoryTheory.nerve (CategoryTheory.Join A B))),
      e.toFun = (SSet.toTop.map (CategoryTheory.nerveMap (projection D))).hom) ∧
    (IsEmpty A → Nonempty (SSet.toTop.obj (CategoryTheory.nerve (CategoryTheory.Join A B)) ≃ₜ
      SSet.toTop.obj (CategoryTheory.nerve B))) ∧
    (IsEmpty B → Nonempty (SSet.toTop.obj (CategoryTheory.nerve (CategoryTheory.Join A B)) ≃ₜ
      SSet.toTop.obj (CategoryTheory.nerve A))) := by
  sorry

end
end WeakUnits.Geometry.Subdivision.SpaceTest
