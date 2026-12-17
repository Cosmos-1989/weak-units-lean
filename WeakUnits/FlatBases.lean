module
public import WeakUnits.RecoverLabels

@[expose] public section

/-! # Flattening is an isomorphism on actual bases and their active maps -/
namespace WeakUnits.Rewriting
open Interval Stack Axis Cube CutMaps Join
variable {P : Rules} {Z : Three P} {a : Cell3 Z}

theorem raise_inj (Z : Three P) : Function.Injective (raiseHom Z).app := by
  intro x y e
  have t : raiseArrow (Z := Z) x = raiseArrow (Z := Z) y := Subtype.ext e
  exact (flatten_raise x).symm.trans ((congrArg flatten t).trans (flatten_raise y))

theorem spaceDiscrete (a : Cell3 Z) :
    a.Discrete ↔ ∀ i j, ¬ (spaceBook Z).R a i j :=
  (Marked.exists_script a).choose_spec.choose_spec.discrete_iff

namespace SpaceBase

theorem discrete_part {n : Nat} {d : Axis} (p : Chain ((strict Z).layer d) n)
    (h : Cell3.Discrete p.total) (k l u v) : Cell3.Discrete (p.part k l u v) := by
  have f {x y t : Cell3 Z} (m : ((strict Z).layer d).Seq x y t) (g : t.Discrete) :
      x.Discrete ∧ y.Discrete := by
    have e : d.Fits x.src y.src := by
      cases d
      · trivial
      exact m.1
    apply (discrete_product e).mp
    have r : d.lower x y = t := by cases d <;> exact m.2
    rw [r]
    exact g
  exact (f (p.join k l n u v (Nat.le_refl _))
    (f (p.cut k (Nat.le_trans u v)) h).2).1

theorem discrete (h : a.Discrete) (p : SpaceBase a) (i j l u v) :
    Cell3.Discrete ((p.label.string i).part j l u v) := by
  have t : Cell3.Discrete p.label.base.total := p.total.symm ▸ h
  have e : Cell3.Discrete (p.label.base.edge i) :=
    discrete_part (d := horizontal) p.label.base t _ _ _ _
  rw [Label.base_edge] at e
  exact discrete_part (d := vertical) _ e j l u v

theorem expands (h : a.Discrete) (p : SpaceBase a) :
    ∀ i j l u v, ∃ x, (raiseHom Z).app x = (p.label.string i).part j l u v :=
  fun i j l u v => ⟨_,congrArg Subtype.val (raise_flatten ⟨_,discrete h p i j l u v⟩)⟩

noncomputable def iso (h : a.Discrete) {b : Cell Z.enlarged} (e : (raiseHom Z).app b = a) :
    OrderIso (Over.all (free Z.enlarged).stack b) (Over.all (strict Z).high.stack a) where
  to := (raiseHom Z).project ((raiseHom Z).reflect_inj (raise_inj Z)) e
  reflect := (raiseHom Z).faithful (raise_inj Z) e
  inj := (raiseHom Z).project_inj (raise_inj Z) e
  onto p := (raiseHom Z).lift_over (raise_inj Z) p e (expands h p)

noncomputable def correspondence (h : a.Discrete) :
    OrderIso (Over.all (free Z.enlarged).stack (flatten ⟨a,h⟩)) (Over.all (strict Z).high.stack a) :=
  iso h (congrArg Subtype.val (raise_flatten ⟨a,h⟩))

theorem raised_globe {z : Z.shape.Box} (p : SpaceBase (Cell3.single (atom Z z))) :
    (Theta.Support.thetaSystem 2).globe p.shape := by
  have k := raise_new Z z
  have d : (Cell3.single (atom Z z)).Discrete := k ▸ (raiseArrow _).property
  obtain ⟨q,rfl⟩ := (iso d (b := Cell.box Z.enlarged (.inl z)) k).onto p
  exact plane_atomic q

end SpaceBase
end WeakUnits.Rewriting
