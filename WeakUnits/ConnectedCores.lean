module
public import WeakUnits.SpineCriteria

@[expose] public section

/-! # Connectedness of the Segal core at every finite level -/
namespace WeakUnits.Theta.Strings
open Site Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {S : Support C} {x y z : C.Obj} {X Y Z : Shape C}
    {m n : Nat} {K L : SetPre (wreath C)}

def ConstantOn (S : Support C) : Prop :=
  ∀ (x : C.Obj) (D : Type), UniqueOn (discrete C D) (S.core x) (full _)

theorem sections_constant {B : Cat} {D : Type} {z : B.Obj} {A : Part (yo (C := B) z)}
    (f : Label A (discrete B D)) (t : D) :
    (∀ {x} (a : B.hom x z) g, f.val a g = t) → sections (discrete B D) A t = f :=
  fun h => Label.ext fun a g => (h a g).symm

theorem constant_cover {R : Columns X} (h : ∀ j, ∃ x, ∃ a : C.hom x (X.slot j), (R j).has a)
    (D : Type) : UniqueOn (discrete (wreath C) D) (cover R) (full _) := by
  apply bij_unique
  · intro u v e
    exact Label.at_eq e _ (contains_vertex R (vertex X 0 (Nat.zero_le _)))
  intro p
  let a := Chart.read p
  let t := a.obj 0 (Nat.zero_le _)
  have all (i hi) : a.obj i hi = t := by
    induction i with
    | zero => rfl
    | succ i ih =>
      let j : Fin X.len := ⟨i,hi⟩
      obtain ⟨x,g,k⟩ := h j
      exact (a.right j g k).symm.trans ((a.left j g k).trans (ih _))
  refine ⟨t,sections_constant p t ?_⟩
  rintro Y _ (⟨i,hi,rfl⟩|⟨j,x,g,k,f,rfl⟩)
  · exact (p.natural ((wreath C).last Y) _ (contains_vertex R (vertex X i hi))).trans (all i hi)
  exact (p.natural f _ (contains_edge j g k)).trans ((a.left j g k).trans (all _ _))

theorem theta_constant (n) : ConstantOn (Support.thetaSystem n) := by
  cases n with
  | zero =>
    intro x D
    have e : (Support.thetaSystem 0).core x = full _ :=
      Part.ext fun _ => iff_of_true trivial trivial
    rw [e]
    exact UniqueOn.refl _ _
  | succ n =>
    intro X D
    change UniqueOn _ ((Support.wreathSystem (Support.thetaSystem n)).core X) _
    erw [← cover_core (Support.thetaSystem n) X]
    apply constant_cover
    intro i
    obtain ⟨x,f,h,k⟩ := (Collapse.thetaCells n).point (Shape.slot X i)
    exact ⟨x,f,(Support.thetaSystem n).coreAt k h⟩

theorem same_endpoints (c : ConstantOn S) (p : Label (S.core x) (homs K)) :
    ∃ l r : K.obj (pt C), ∀ {y} (g : C.hom y x) h,
      src K (p.val g h) = l ∧ dst K (p.val g h) = r := by
  let a : Label (S.core x) (discrete C (K.obj (pt C))) :=
    ⟨fun g h => src K (p.val g h),fun f g h =>
      (congrArg (src K) (p.natural f g h)).trans (src_res f _)⟩
  let b : Label (S.core x) (discrete C (K.obj (pt C))) :=
    ⟨fun g h => dst K (p.val g h),fun f g h =>
      (congrArg (dst K) (p.natural f g h)).trans (dst_res f _)⟩
  obtain ⟨l,u⟩ := (c x _).onto a
  obtain ⟨r,v⟩ := (c x _).onto b
  exact ⟨l.point,r.point,fun f k => ⟨(Label.at_eq u f k).symm.trans (l.repr f).symm,
    (Label.at_eq v f k).symm.trans (r.repr f).symm⟩⟩

end WeakUnits.Theta.Strings
