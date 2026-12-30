module
public import WeakUnits.Suspension

@[expose] public section

/-! # Positive maps on every finite wreath category -/
namespace WeakUnits.Theta
open Site
namespace Positive
open Strings Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {x y z : C.Obj} {X Y Z : Shape C} {m n k : Nat}

def Increasing (f : Arrow m n) :=
  ∀ i j hi hj, i < j → f.atV i hi < f.atV j hj

namespace Increasing

theorem ident (m) : Increasing (Arrow.ident m) := fun _ _ _ _ h => h

theorem comp {f : Arrow m n} {g : Arrow n k} (p : Increasing f) (q : Increasing g) :
    Increasing (f.comp g) := fun _ _ _ _ h => q _ _ _ _ (p _ _ _ _ h)

theorem step {f : Arrow m n} (h : Increasing f) (i : Fin m) :
    f.atV i.val (Nat.le_of_lt i.isLt) < f.atV (i.val+1) i.isLt :=
  h _ _ _ _ (Nat.lt_succ_self _)

theorem hits {f : Arrow m n} (h : Increasing f) (i : Fin m) : ∃ j, Cross f i j :=
  ⟨⟨_,Nat.lt_of_lt_of_le (h.step i) (f.bound _ i.isLt)⟩,Nat.le_refl _,h.step i⟩

theorem of_hits {f : Arrow m n} (h : ∀ i, ∃ j, Cross f i j) : Increasing f := by
  intro i j hi hj t
  obtain ⟨l,u,v⟩ := h ⟨i,Nat.lt_of_lt_of_le t hj⟩
  exact Nat.lt_of_le_of_lt u (Nat.lt_of_lt_of_le v (f.mono _ _ _ _ t))

theorem cancel {f : Arrow m n} {g : Arrow n k} (h : Increasing (f.comp g)) :
    Increasing f := by
  apply of_hits
  intro i
  obtain ⟨_,u⟩ := hits h i
  obtain ⟨j,v,_⟩ := split_cross u
  exact ⟨j,v⟩

theorem mono {f : Arrow m n} (h : Increasing f) {i j hi hj}
    (e : f.atV i hi = f.atV j hj) : i = j :=
  Nat.le_antisymm (Nat.le_of_not_gt (fun t => Nat.ne_of_lt (h _ _ _ _ t) e.symm))
    (Nat.le_of_not_gt (fun t => Nat.ne_of_lt (h _ _ _ _ t) e))

end Increasing

/-- A wide subcategory, specified without imposing a terminal-object
condition on the restricted category. -/
structure Wide (C : Cat) where
  has : ∀ {x y}, C.hom x y → Prop
  unit : ∀ x, has (C.unit x)
  comp : ∀ {x y z} {f : C.hom x y} {g : C.hom y z}, has f → has g → has (C.mul f g)

def Wide.all (C : Cat) : Wide C := ⟨fun _ => True,fun _ => trivial,fun _ _ => trivial⟩

def Wide.step (W : Wide C) : Wide (wreath C) where
  has f := Increasing (Hom.outer f) ∧ ∀ i j h, W.has (Hom.inner f i j h)
  unit X := by
    refine ⟨Increasing.ident _,?_⟩
    intro i j h
    obtain rfl := cross_id h
    exact W.unit _
  comp := by
    intro X Y Z f g u v
    refine ⟨u.1.comp v.1,?_⟩
    intro i j h
    obtain ⟨b,s,t⟩ := split_cross (f := Hom.outer f) (g := Hom.outer g) h
    erw [component f g i b j s t h]
    exact W.comp (u.2 _ _ _) (v.2 _ _ _)

noncomputable def site : (n : Nat) → Wide (theta n) :=
  Nat.rec (motive := fun j => Wide (theta j)) (Wide.all _) (fun _ W => W.step)

theorem up_mem {W : Wide C} {f : C.hom x y} (h : W.has f) : W.step.has (up f) :=
  ⟨Increasing.ident _,fun _ _ _ => h⟩

theorem vertex_mem (W : Wide C) (i hi) : W.step.has (vertex X i hi) :=
  ⟨fun _ _ _ hj h => (Nat.not_lt_of_ge (Nat.zero_le _) (Nat.lt_of_lt_of_le h hj)).elim,
    fun i => Fin.elim0 i⟩

theorem inert {S : Support C} {W : Wide C}
    (h : ∀ {x y} (f : C.hom x y), S.inert f → W.has f)
    {f : Hom X Y} (g : S.wreathSystem.inert f) : W.step.has f :=
  ⟨Increasing.of_hits (Support.Ordinal.covers g.1),fun _ _ k => h _ (g.2 _ _ k)⟩

theorem inert_mem (n) : ∀ {x y} (f : (theta n).hom x y),
    (Support.thetaSystem n).inert f → (site n).has f := by
  induction n with
  | zero => exact fun _ _ => trivial
  | succ n ih => exact fun _ h => inert (S := Support.thetaSystem n) ih h

end Positive
end WeakUnits.Theta
