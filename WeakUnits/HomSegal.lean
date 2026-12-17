module
public import WeakUnits.ConnectedCores

@[expose] public section

/-! # Segal bijections on suspensions and the outer spine -/
namespace WeakUnits.Theta.Strings
open Site Collapse.Wreath
open Pasting (Arrow)
variable {C : Cat} {S : Support C} {x y z : C.Obj} {X Y Z : Shape C}
    {m n : Nat} {K L : SetPre (wreath C)}

theorem core_point (c : ConstantOn S) (x : C.Obj) :
    ∃ y, ∃ f : C.hom y x, (S.core x).has f := by
  apply Classical.byContradiction
  intro h
  have k := c x Bool
  have e := k.one (yoneda (discrete C Bool) (x := x) false).label
    (yoneda (discrete C Bool) (x := x) true).label (Label.ext fun f g => (h ⟨_,f,g⟩).elim)
  exact Bool.false_ne_true (Label.at_eq e (C.unit x) trivial)

theorem hom_strict (c : ConstantOn S) (s : StrictSegal (Support.wreathSystem S) K) :
    StrictSegal S (homs K) := by
  intro x
  have each := (Chart.globes S).mp s (susp x)
  have produce (p : Label (S.core x) (homs K)) :
      ∃ t, sections (homs K) (S.core x) t = p ∧
        ∀ u, sections (homs K) (S.core x) u = p → u = t := by
    obtain ⟨l,r,h⟩ := same_endpoints c p
    let a : Chart K (coreColumns S (susp x)) :=
      { obj := fun i _ => if i = 0 then l else r
        col := fun _ => p
        left := by
          intro y i f u
          obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          exact (h f u).1
        right := fun _ f u => (h f u).2 }
    obtain ⟨t,g,m⟩ := each a
    refine ⟨t,Label.ext ?_,?_⟩
    · intro y f u
      exact (congrArg (fun b => K.res b t) (single f).symm).trans (g.col (0 : Fin 1) f u)
    intro u e
    have post {y} (f : C.hom y x) (k : (S.core x).has f) :
        (homs K).res f u = p.val f k := Label.at_eq e _ _
    obtain ⟨y,f,k⟩ := core_point c x
    apply m
    constructor
    · intro i hi
      have ma : i ≤ 1 := hi
      rcases Nat.eq_or_lt_of_le ma with rfl|lt
      · exact (dst_res f u).symm.trans ((congrArg (dst K) (post f k)).trans (h f k).2)
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
      exact (src_res f u).symm.trans ((congrArg (src K) (post f k)).trans (h f k).1)
    intro y j f k
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (congrArg (fun b => K.res b u) (single f)).trans (post f k)
  apply bij_unique
  · intro a b e
    obtain ⟨_,_,u⟩ := produce (sections _ _ b)
    exact (u _ e).trans (u _ rfl).symm
  exact fun p => ⟨_,(produce p).choose_spec.1⟩

theorem from_spine (c : ConstantOn S) (s : Spine K) (t : StrictSegal S (homs K)) :
    StrictSegal (Support.wreathSystem S) K := by
  apply (Chart.globes S).mpr
  intro X p
  have each (j) := (t (X.slot j)).onto (p.col j)
  let b j := (each j).choose.point
  have ext {y} (j) (g : C.hom y (X.slot j)) (h : (S.core _).has g) :
      (homs K).res g (b j) = (p.col j).val g h :=
    ((each j).choose.repr g).trans (Label.at_eq (each j).choose_spec _ h)
  let v : Strip K X :=
    { obj := p.obj
      col := b
      left := fun j => by
        obtain ⟨y,g,h⟩ := core_point c (X.slot j)
        exact (src_res g _).symm.trans ((congrArg (src K) (ext j g h)).trans (p.left j g h))
      right := fun j => by
        obtain ⟨y,g,h⟩ := core_point c (X.slot j)
        exact (dst_res g _).symm.trans ((congrArg (dst K) (ext j g h)).trans (p.right j g h)) }
  refine ⟨s.build v,⟨s.obj v,?_⟩,?_⟩
  · intro y j g h
    exact (Strip.on_edge _ j g).trans ((congrArg ((homs K).res g) (s.col v j)).trans (ext j g h))
  intro u l
  apply Spine.one s
  rw [Spine.read]
  refine Strip.ext l.obj ?_
  intro j
  have e := (t (X.slot j)).one (yoneda (homs K) ((Strip.read K u).col j)).label (each j).choose
    (Label.ext fun g h => (Strip.on_edge u j g).symm.trans
      ((l.col _ _ h).trans (Label.at_eq (each j).choose_spec _ h).symm))
  exact (Label.point_yo _).symm.trans (congrArg Label.point e)

theorem strict_iff (c : ConstantOn S) :
    StrictSegal (Support.wreathSystem S) K ↔ Spine K ∧ StrictSegal S (homs K) :=
  ⟨fun s => ⟨spine s,hom_strict c s⟩,fun g => from_spine c g.1 g.2⟩

end WeakUnits.Theta.Strings
