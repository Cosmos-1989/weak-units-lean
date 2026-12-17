module
public import WeakUnits.SourceBases

@[expose] public section

/-! # Recovering a diagram in a subalgebra from its labelled intervals -/
namespace WeakUnits.Rewriting.Algebra.Hom
open Interval Stack
variable {E : Type} {A B : Algebra E} (F : Hom A B) (r : Function.Injective F.app)
    {n : Nat} {X : Stack.Board} {a : A.hom} {b : B.hom}

include r
theorem lift_string (p : Chain B.vertical n)
    (w : ∀ i j h k, ∃ x, F.app x = p.part i j h k) :
    ∃ q, F.string q = p := by
  let t := fun i j h k => (w i j h k).choose
  have e (i j h k) : F.app (t i j h k) = p.part i j h k := (w i j h k).choose_spec
  have s (i j h k) : A.src (t i j h k) = B.src (p.part i j h k) :=
    (F.src _).symm.trans (congrArg B.src (e _ _ _ _))
  have d (i j h k) : A.dst (t i j h k) = B.dst (p.part i j h k) :=
    (F.dst _).symm.trans (congrArg B.dst (e _ _ _ _))
  let q : Chain A.vertical n := {
    part := t
    idle i hi := by
      apply r
      change F.app (t _ _ _ _) = F.app (A.id (A.src (t _ _ _ _)))
      rw [e,F.unit,s]
      exact p.idle i hi
    join i j k u v z := by
      have g := p.join i j k u v z
      have m : A.dst (t i j u (Nat.le_trans v z)) = A.src (t j k v z) :=
        (d _ _ _ _).trans (g.1.trans (s _ _ _ _).symm)
      refine ⟨m,r ?_⟩
      change F.app (A.seq _ _) = F.app _
      rw [F.seq _ _ m,e,e,e]
      exact g.2 }
  exact ⟨q,Chain.ext e⟩

theorem lift_panel (p : Label B.stack X)
    (w : ∀ i j l h k, ∃ x, F.app x = (p.string i).part j l h k) :
    ∃ q, F.panel q = p := by
  have e := fun i => F.lift_string r (p.string i) (w i)
  let q : Label A.stack X := {
    obj _ _ := ()
    col i := (e i).choose
    src _ := rfl
    dst _ := rfl }
  exact ⟨q,Enriched.Panel.ext (fun _ _ => rfl) (fun i => (e i).choose_spec)⟩

theorem lift_over (p : Over B.stack b) (e : F.app a = b)
    (w : ∀ i j l h k, ∃ x, F.app x = (p.label.string i).part j l h k) :
    ∃ q, F.project (F.reflect_inj r) e q = p := by
  obtain ⟨q,t⟩ := F.lift_panel r p.label w
  have u : q.base.total = a := r ((F.total q).symm.trans (by rw [t,p.total,e]))
  have v := (F.base_pos (F.reflect_inj r) q).mp (by rw [t]; exact p.basePos)
  have m := fun i => (F.string_pos (F.reflect_inj r) q i).mp (by rw [t]; exact p.live _)
  exact ⟨⟨_,q,u,v,m⟩,Over.ext (congrArg (Sigma.mk p.shape) t)⟩

end WeakUnits.Rewriting.Algebra.Hom
