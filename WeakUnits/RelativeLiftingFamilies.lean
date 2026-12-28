module
public import WeakUnits.MonicExtensions
public import WeakUnits.LargeBox

@[expose] public section

/-! # Families of lifts of a trivial fibration with prescribed values along a monomorphism -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
universe u v w z r
variable {n : Nat} {A : Space.{u} n} {B : Space.{v} n} {X : Space.{w} n}
    {Y : Space.{z} n} {T : Space.{r} n} {i : Hom A B} {f : Hom X Y}

theorem Trivial.on_box (d : Trivial f) {U : Part A} {V : Part B}
    {l : Hom (prod U.obj B) X} {r : Hom (prod A V.obj) X} (h : Compatible l r)
    (b : Hom (prod A B) Y)
    (a : ∀ {p k} (x : U.obj.pt p k) (y : B.pt p k), f.app (l.app (x,y)) = b.app (x.val,y))
    (c : ∀ {p k} (x : A.pt p k) (y : V.obj.pt p k), f.app (r.app (x,y)) = b.app (x,y.val)) :
    ∃ g : Hom (prod A B) X, g.comp f = b ∧
      (∀ {p k} (x : U.obj.pt p k) (y : B.pt p k), g.app (x.val,y) = l.app (x,y)) ∧
      (∀ {p k} (x : A.pt p k) (y : V.obj.pt p k), g.app (x,y.val) = r.app (x,y)) := by
  have e : (glue h).comp f = (incl (box U V)).comp b := by
    apply Hom.ext
    rintro p k ⟨⟨x,y⟩,hx|hy⟩
    · exact (congrArg f.app (on_left (lft := l) (rgt := r) ⟨x,hx⟩ y (.inl hx))).trans (a _ _)
    · exact (congrArg f.app (on_right h x ⟨y,hy⟩ (.inr hy))).trans (c _ _)
  obtain ⟨g,s,t⟩ := all_lifts d (box U V) (glue h) b e
  exact ⟨g,t,fun x y => (app_eq s ⟨(x.val,y),.inl x.property⟩).trans (on_left x y (.inl x.property)),
    fun x y => (app_eq s ⟨(x,y.val),.inr y.property⟩).trans (on_right h x y (.inr y.property))⟩

theorem Trivial.relative (d : Trivial f) (m : Mono i) (U : Part T)
    (a : Hom (prod U.obj B) X) (s : Hom (prod T A) X) (b : Hom (prod T B) Y)
    (h : ∀ {p k} (t : U.obj.pt p k) (x : A.pt p k), a.app (t,i.app x) = s.app (t.val,x))
    (u : ∀ {p k} (t : U.obj.pt p k) (y : B.pt p k), f.app (a.app (t,y)) = b.app (t.val,y))
    (v : ∀ {p k} (t : T.pt p k) (x : A.pt p k), f.app (s.app (t,x)) = b.app (t,i.app x)) :
    ∃ g : Hom (prod T B) X, g.comp f = b ∧
      (∀ {p k} (t : U.obj.pt p k) (y : B.pt p k), g.app (t.val,y) = a.app (t,y)) ∧
      (∀ {p k} (t : T.pt p k) (x : A.pt p k), g.app (t,i.app x) = s.app (t,x)) := by
  let r := (prodMap (Hom.id T) m.decode).comp s
  have e : Compatible a r := by
    intro p k t x
    exact (congrArg (fun y => a.app (t,y)) (app_eq m.onto x).symm).trans (h t _)
  obtain ⟨g,w,j,l⟩ := d.on_box e b u fun t y =>
    (v t (m.decode.app y)).trans (congrArg (fun z => b.app (t,z)) (app_eq m.onto y))
  exact ⟨g,w,j,fun t x => (l t ⟨i.app x,x,rfl⟩).trans
    (congrArg (fun z => s.app (t,z)) (m.origin x))⟩

end
end WeakUnits.Rezk.Kan
