module
public import WeakUnits.RelativeClasses

@[expose] public section

/-! # Trivial fibrations induce bijections on fixed-boundary classes -/
namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v w z
variable {n m k l : Nat} {p q r : Shape n}
variable {B : Space.{u} n} {A : Part B} {X Y Z : Space.{1} n} {x : Hom A.obj X}
namespace Ext
variable {a b c : Ext A x} {f : Hom X Y}

theorem lift (e : Trivial f) (y : Ext A (x.comp f)) : ∃ a : Ext A x, map f a = y := by
  obtain ⟨v,h,k⟩ := all_lifts e A x y.val y.property.symm
  exact ⟨⟨v,h⟩,Subtype.ext k⟩

def constant (x : Hom A.obj X) : Hom (prod (time n) A.obj) X := (forget A.obj).comp x

theorem compatible (a b : Ext A x) :
    Compatible (U := boundary n) (V := A) (endpoint a.val b.val) (constant x) := by
  intro p k t y
  change (chooseEnd a.val b.val (t.val.app 0)).app y.val = x.app y
  unfold chooseEnd
  split
  · exact app_eq a.property y
  exact app_eq b.property y

theorem edge_lift (e : Trivial f) (h : Edge (map f a) (map f b)) : Nonempty (Edge a b) := by
  have sq : (glue (compatible a b)).comp f = (incl _).comp h.hom := by
    apply Hom.ext
    rintro p k ⟨⟨t,y⟩,v⟩
    change Const t ∨ A.has y at v
    rcases v with j|j
    · refine (congrArg f.app (on_left (U := boundary n) (V := A) (lft := endpoint a.val b.val)
        (rgt := constant x) ⟨t,j⟩ y (.inl j))).trans ?_
      change f.app ((chooseEnd a.val b.val (t.app 0)).app y) = h.hom.app (t,y)
      have k : t.app 0 = 0 ∨ t.app 0 = 1 :=
        (fun i : Fin 2 => show i = 0 ∨ i = 1 from by omega) _
      rcases k with l|l
      · rw [l,(Kan.constant j).trans (congrArg (fun i => atTime i _) l)]
        exact (app_eq h.left y).symm
      rw [l,(Kan.constant j).trans (congrArg (fun i => atTime i _) l)]
      exact (app_eq h.right y).symm
    exact (congrArg f.app (on_right (compatible a b) t ⟨y,j⟩ (.inr j))).trans
      (app_eq h.fixed (t,⟨y,j⟩)).symm
  obtain ⟨w,r,_⟩ := all_lifts e _ _ _ sq
  have side {p k} (t : (boundary n).obj.pt p k) (y : B.pt p k) :
      w.app (t.val,y) = (endpoint a.val b.val).app (t,y) :=
    (app_eq r ⟨(t.val,y),.inl t.property⟩).trans (on_left t y (.inl t.property))
  exact ⟨⟨w,Hom.ext fun y => side ⟨atTime 0 _,fun _ => rfl⟩ y,
    Hom.ext fun y => side ⟨atTime 1 _,fun _ => rfl⟩ y,Hom.ext fun t =>
      (app_eq r ⟨(t.1,t.2.val),.inr t.2.property⟩).trans
        (on_right (compatible a b) _ t.2 (.inr t.2.property))⟩⟩


theorem reflect (e : Trivial f) (r : Rel (map f a) (map f b)) : Rel a b := by
  have z {u v : Ext A (x.comp f)} (d : Rel u v) :
      ∀ a b : Ext A x, map f a = u → map f b = v → Rel a b := by
    induction d with
    | step h =>
      rintro a b rfl rfl
      exact .step (Classical.choice (edge_lift e h))
    | refl u =>
      intro a b l t
      apply Rel.step
      apply Classical.choice
      exact edge_lift e ⟨(forget B).comp u.val,congrArg Subtype.val l.symm,
        congrArg Subtype.val t.symm,congrArg (Hom.comp (forget _)) u.property⟩
    | symm _ t => exact fun _ _ l r => (t _ _ r l).symm
    | @trans u v w _ _ i j =>
      obtain ⟨m,s⟩ := lift e v
      exact fun _ _ l r => (i _ _ l s).trans (j _ _ s r)
  exact z r a b rfl rfl

theorem bijective (A : Part B) (x : Hom A.obj X) (e : Trivial f) : Bijective A x f := by
  constructor
  · intro u v
    induction u using Quotient.inductionOn with | _ a =>
    induction v using Quotient.inductionOn with | _ b =>
    exact fun h => Quotient.sound (reflect e (a := a) (b := b) (Quotient.exact h))
  intro u
  induction u using Quotient.inductionOn with | _ a =>
  obtain ⟨b,rfl⟩ := lift e a
  exact ⟨Quotient.mk _ b,rfl⟩

end Ext

end
end WeakUnits.Rezk.Kan
