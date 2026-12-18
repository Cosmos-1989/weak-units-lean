module
public import WeakUnits.AnchoredPaths

@[expose] public section

/-! # Transport of vertices and components along an edge with either endpoint prescribed -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Arc
variable {p : Map X Y} {a b c : X.obj 0} {u v : X.obj 1} {i : Fin 2}

theorem lift (k : KanFibration p) (u : Y.obj 1) (i : Fin 2)
    (a : X.obj 0) (h : p.app a = atEnd u i) :
    ∃ v : X.obj 1, atEnd v i = a ∧ p.app v = u := by
  let T := discrete Unit
  let s : Map T X := ⟨fun _ => X.constant a _,fun t _ => (X.constant_natural a t).symm⟩
  let g : Map (Track.slab T) Y := ⟨fun t => Y.act t.2 u,fun v t => (Y.comp v t.2 u).symm⟩
  have e {n} (x : T.obj n) : p.app (s.app x) = g.app (x,const i n) :=
    (p.natural (Arrow.drop n) a).trans ((congrArg (fun y => Y.constant y n) h).trans
      (Y.comp (Arrow.drop n) (const i 0) u))
  obtain ⟨l,r,_,t⟩ := Track.relative (U := empty T) k s g i e (fun _ k => k.elim)
  exact ⟨l.app (m := 1) ((),Arrow.ident 1),
    ((l.natural (const i 0) ((),Arrow.ident 1)).symm.trans ((r (n := 0) ()).trans
      (X.constant_zero a))), (t (n := 1) () _).trans (Y.ident u)⟩

theorem lift_rel (k : KanFibration p) {q : Map Y Z} {b c : Y.obj 0}
    (h : Rel q b c) (a : X.obj 0) (e : p.app a = b) :
    ∃ t, Rel (p.thenMap q) a t ∧ p.app t = c := by
  have both : (∀ x, p.app x = b → ∃ t, Rel (p.thenMap q) x t ∧ p.app t = c) ∧
      (∀ x, p.app x = c → ∃ t, Rel (p.thenMap q) x t ∧ p.app t = b) := by
    clear a e
    induction h with
    | step d =>
      obtain ⟨u,rfl,rfl,g⟩ := d
      have s (v : X.obj 1) (e : p.app v = u) : Still (p.thenMap q) v := by
        change ∃ z, q.app (p.app v) = _
        rw [e]
        exact g
      constructor
      · intro x t
        obtain ⟨v,rfl,e⟩ := lift k u 0 x t
        exact ⟨_,.step (s v e) rfl rfl,(natural p _ _).trans (congrArg (fun w => atEnd w 1) e)⟩
      · intro x t
        obtain ⟨v,rfl,e⟩ := lift k u 1 x t
        exact ⟨_,.symm (.step (s v e) rfl rfl),(natural p _ _).trans (congrArg (fun w => atEnd w 0) e)⟩
    | rev _ ih => exact ih.symm
    | concat _ _ ih jh =>
      constructor
      · intro x t
        obtain ⟨y,h,e⟩ := ih.1 x t
        obtain ⟨z,k,f⟩ := jh.1 y e
        exact ⟨z,h.trans k,f⟩
      · intro x t
        obtain ⟨y,h,e⟩ := jh.2 x t
        obtain ⟨z,k,f⟩ := ih.2 y e
        exact ⟨z,h.trans k,f⟩
  exact both.1 a e

end Arc
end WeakUnits.Pasting
