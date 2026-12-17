module
public import WeakUnits.ProductNames

@[expose] public section

/-! # Recovering the factors of a lower product from their input faces

The two components of a lower product can change length independently.
The input faces suffice to distinguish which component has taken a step.
-/
namespace WeakUnits.Rewriting
open Cube Marked
variable {P : Rules} {Z : Three P} {I J I' J' : Type} {d : Axis} {w : Slot}
    {x y : Cell P} {a b : Action Z}

theorem Slot.mount_inj (e : a.atSide false = b.atSide false) (k : w.Ok a y)
    (h : w.mount y a = w.mount y b) : a = b := by
  obtain ⟨p,s⟩ := (a.atSide false).rep
  obtain ⟨q,rfl⟩ := y.rep
  have h' : w.Fits (Cell.ofPath p) (Cell.ofPath q) := s ▸ k.side false
  obtain ⟨M,N,B,u,v,o⟩ := (w.segment p q h').draw
  have t : a.atSide false = M.state := s.trans (congrArg Cell.ofPath u.symm)
  apply action_eq t (e.symm.trans t) (congrArg (fun f => f.rule ()) h)
  intro i
  rw [← support_in_slot h' B u v o s,← support_in_slot h' B u v o (e.symm.trans s),h]

theorem Axis.different (h : d.Fits (a.atSide false) (b.atSide false)) :
    d.L.mount (b.atSide false) a ≠ d.R.mount (a.atSide false) b := by
  have t := (Axis.cross h).start
  intro e
  obtain ⟨D,u⟩ := Board.exists_state ((d.L.mount (b.atSide false) a).atSide false)
  obtain ⟨_,v⟩ := support_nonempty u.symm
  exact t.separate u.symm v (e ▸ v)

variable {p : Script Z I} {q : Script Z J} {p' : Script Z I'} {q' : Script Z J'}
    {u : Script Z (I ⊕ J)} {u' : Script Z (I' ⊕ J')}

theorem Weave.recover (h : Weave d x y p q u) (e : d.Fits x y)
    (g : Weave d x y p' q' u') (t : plain u = plain u') :
    plain p = plain p' ∧ plain q = plain q' := by
  induction h generalizing p' q' u' with
  | nil =>
    cases g with
    | nil => exact ⟨rfl,rfl⟩
    | left | right => cases t
  | @left x y p q u i a s _ ih =>
    subst x
    cases g with
    | nil => cases t
    | left j b r v =>
      obtain ⟨m,n⟩ := List.cons.inj t
      obtain rfl := Slot.mount_inj r ((d.L.ok_side _ _ false).mpr e.left) m
      obtain ⟨l,k⟩ := ih (e.replace (a.parallel _ _) (.refl _)) v n
      exact ⟨congrArg (List.cons a) l,k⟩
    | right j b r v =>
      subst y
      exact False.elim (Axis.different e (List.cons.inj t).1)
  | @right x y p q u i a s _ ih =>
    subst y
    cases g with
    | nil => cases t
    | right j b r v =>
      obtain ⟨m,n⟩ := List.cons.inj t
      obtain rfl := Slot.mount_inj r ((d.R.ok_side _ _ false).mpr e.right) m
      obtain ⟨l,k⟩ := ih (e.replace (.refl _) (a.parallel _ _)) v n
      exact ⟨l,congrArg (List.cons a) k⟩
    | left j b r v =>
      subst x
      exact False.elim (Axis.different e (List.cons.inj t).1.symm)

theorem Axis.lower_inj {a b c f : Cell3 Z} (e : d.Fits a.src b.src)
    (x : a.src = c.src) (y : b.src = f.src) (h : d.lower a b = d.lower c f) :
    a = c ∧ b = f := by
  obtain ⟨_,p,r⟩ := exists_script a
  obtain ⟨_,q,s⟩ := exists_script b
  obtain ⟨_,v,t⟩ := exists_script c
  obtain ⟨_,w,z⟩ := exists_script f
  have e' : d.Fits c.src f.src := by rwa [← x,← y]
  have m := r.product s e
  rw [h] at m
  obtain ⟨g,k⟩ := (t.product z e').identify m
  obtain ⟨l,j,rl,rj,hj⟩ := (Weave.histories e r.runs s.runs).mp (Reach.symm k)
  have o := Weave.packed d t.runs z.runs
  have eq : plain (repaint g (d.packed f.src c.dst v w)) = plain (d.packed f.src c.dst v w) :=
    plain_repaint _ _
  rw [x,y] at hj
  obtain ⟨u,v'⟩ := hj.recover e' o eq
  have same {i j : Cell3 Z} {l k} (p : i.Presents l) (q : j.Presents k) (a : i.src = j.src)
      (s : Exchange3 l k) : i = j := by
    obtain ⟨_,rfl,rfl⟩ := p
    obtain ⟨_,rfl,rfl⟩ := q
    exact Cell3.eq.mpr ⟨a,s⟩
  exact ⟨same r.rep t.rep x (u ▸ rl.forget),same s.rep z.rep y (v' ▸ rj.forget)⟩

end WeakUnits.Rewriting
