module
public import WeakUnits.Weave

@[expose] public section

/-! # Recovering the two histories after arbitrary ambient exchanges -/
namespace WeakUnits.Rewriting.Weave
open Cube Marked
variable {P : Rules} {Z : Three P} {I J : Type} {d : Axis}
    {x x' y y' : Cell P} {p : Script Z I} {q : Script Z J}
    {u v : Script Z (I ⊕ J)} {a b c f : Action Z}

theorem pair {i j : I ⊕ J}
    (m : Weave d x y p q ((i,a)::(j,b)::u)) (e : d.Fits x y) (g : Swap a b c f) :
    ∃ p' q', Reach p p' ∧ Reach q q' ∧ Weave d x y p' q' ((j,c)::(i,f)::u) := by
  cases m with
  | left i a k t =>
    subst x
    cases t with
    | left j b w r =>
      have h := (d.L.ok_side a y false).mpr e.left
      obtain ⟨a',b',s,rfl,rfl⟩ := Slot.restrict_swap w h g
      rw [← s.finish.meet] at r
      exact ⟨_,_,.step (.first _ _ _ s),.refl _,.left _ _ s.start.meet
        (.left _ _ s.reverse.middle.meet r)⟩
    | right j b w r =>
      subst y
      obtain ⟨rfl,rfl⟩ := g.unique (Axis.cross e)
      exact ⟨_,_,.refl _,.refl _,.right _ _ rfl (.left _ _ rfl r)⟩
  | right i a k t =>
    subst y
    cases t with
    | left j b w r =>
      subst x
      obtain ⟨rfl,rfl⟩ := g.unique (Axis.cross e).reverse
      exact ⟨_,_,.refl _,.refl _,.left _ _ rfl (.right _ _ rfl r)⟩
    | right j b w r =>
      have h := (d.R.ok_side a x false).mpr e.right
      obtain ⟨a',b',s,rfl,rfl⟩ := Slot.restrict_swap w h g
      rw [← s.finish.meet] at r
      exact ⟨_,_,.refl _,.step (.first _ _ _ s),.right _ _ s.start.meet
        (.right _ _ s.reverse.middle.meet r)⟩

theorem move (m : Weave d x y p q u) (e : d.Fits x y) (h : Move u v) :
    ∃ p' q', Reach p p' ∧ Reach q q' ∧ Weave d x y p' q' v := by
  induction h generalizing x y p q with
  | first i j u g => exact m.pair e g
  | later a _ ih =>
    cases m with
    | left i a k t =>
      subst x
      obtain ⟨_,_,r,s,b⟩ := ih t (e.replace (a.parallel _ _) (.refl _))
      exact ⟨_,_,r.cons _,s,.left _ _ rfl b⟩
    | right i a k t =>
      subst y
      obtain ⟨_,_,r,s,b⟩ := ih t (e.replace (.refl _) (a.parallel _ _))
      exact ⟨_,_,r,s.cons _,.right _ _ rfl b⟩

theorem project (m : Weave d x y p q u) (e : d.Fits x y) (h : Reach u v) :
    ∃ p' q', Reach p p' ∧ Reach q q' ∧ Weave d x y p' q' v := by
  obtain ⟨_,a⟩ := h
  induction a generalizing p q with
  | done => exact ⟨_,_,.refl _,.refl _,m⟩
  | next g _ _ ih =>
    obtain ⟨_,_,r,s,b⟩ := m.move e g
    obtain ⟨_,_,t,w,c⟩ := ih b
    exact ⟨_,_,r.trans t,s.trans w,c⟩

theorem histories (e : d.Fits x y) (r : Run3 x (plain p) x') (s : Run3 y (plain q) y') :
    Reach (d.packed y x' p q) v ↔
      ∃ p' q', Reach p p' ∧ Reach q q' ∧ Weave d x y p' q' v := by
  constructor
  · exact (packed d r s).project e
  rintro ⟨_,_,k,l,m⟩
  exact (e.packed r s k l).trans (m.normal e (k.forget.preserves r) (l.forget.preserves s)).symm

end WeakUnits.Rewriting.Weave
