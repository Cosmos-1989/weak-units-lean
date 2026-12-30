module
public import WeakUnits.VisibleEqualsCoverage

@[expose] public section

/-! # Single simultaneous homotopies between positive labellings -/
namespace WeakUnits.Cells.Native.Recognition.Visible
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Pasting (ConnectedBy connectedBy_iff)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {U : Tower w S n} {Y : B → Pre (theta n)}
variable {C : Cat} {W : Wide C} {P Q : Space W}

def Path (p q : Mor P Q) :=
  ∃ H : ∀ x, Pasting.Homotopy (p.val x) (q.val x),
    ∀ {x y m} (f : C.hom x y) (e : W.has f) (t : (P.obj y).obj m) (u : Pasting.Arrow m 1),
      (H x).run ((P.act f e).app t) u = (Q.act f e).app ((H y).run t u)

theorem path_iff (p q : Mor P Q) (k : Fibrant Q) :
    Path p q ↔ (P.maps Q).cls p.plain = (P.maps Q).cls q.plain := by
  constructor
  · rintro ⟨H,r⟩
    let z : (P.maps Q).obj 1 :=
      { val x := ⟨fun t => (H x).run t.1 t.2,fun v t => (H x).natural v t.1 t.2⟩
        natural f e t := r f e t.1 t.2 }
    exact Quotient.sound (Components.Path.step (G := (P.maps Q).edges)
      ⟨z,Mor.ext fun x _ t => (H x).start t.1,Mor.ext fun x _ t => (H x).finish t.1⟩)
  intro e
  obtain ⟨z,a,b⟩ := Indexed.Stage₀.connected (k.mapping_kan P) e
  have i : Mor.forget (Pasting.Arc.atEnd z 0) = p := congrArg Mor.forget a
  have j : Mor.forget (Pasting.Arc.atEnd z 1) = q := congrArg Mor.forget b
  rw [← i,← j]
  exact ⟨fun x => ⟨fun t u => (z.val x).app (t,u),fun v t u => (z.val x).natural v (t,u),
    fun _ => rfl,fun _ => rfl⟩,fun f h t u => z.natural f h (t,u)⟩

theorem restrict_related {X Y : Pre C} {p q : Transform X Y} (r : Related p q)
    (l : Mor P (restrict W X)) :
    (P.maps (restrict W Y)).cls (l.seq (arrow W p)).plain =
    (P.maps (restrict W Y)).cls (l.seq (arrow W q)).plain :=
  congrArg (l.into (restrict W Y)).components (congrArg (restriction W X Y).components r)

end
end WeakUnits.Cells.Native.Recognition.Visible
