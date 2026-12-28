module
public import WeakUnits.TowerCovers

@[expose] public section

/-! # Pullback of component coverage on prescribed boundaries along strict covers -/

namespace WeakUnits.Cells.Native.Tower.Strict
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Labels (FamilyOf atoms down entry ClassOf Correct point cell inner room)
open Outer (CompleteSegal ob)
open Labels.Joint (individual Dense)
open Recognition (Covers)
open Coord
noncomputable section
variable {B C : Type} {d n w : Nat} {S : Signature B d w} {T : Signature C d w}
    {f : FaceMap S T} {X : Tower w S n} {Y : Tower w T n}

variable {h : d < w} {A : Layer S} {L : Layer T} {m : Step f A L}
    {U : Tower w A.next n} {V : Tower w L.next n}
    {Z : C → Pre (theta (n+1))}

theorem pre_point (p : Strict m.next U V) (q : Recognition.Family (Tower.step h L V) Z)
    {a : B} (x : A.X a) :
    point (pre (Strict.step m p) q a) x = point (q (f.map a)) (m.val a x) :=
  congrArg ((q _).val _ |>.app (m := 0)) (String.point_map p.onNerve x)

theorem pre_inner (p : Strict m.next U V) (q : Recognition.Family (Tower.step h L V) Z) :
    Covers U (individual (pre (Strict.step m p) q)) ↔
    Covers U (pre p (individual q)) := by
  apply congr_coverage
  · intro a
    exact congr (congrArg (Outer.Action.hom (Z (f.map a.wall))) (pre_point p q a.src)) (pre_point p q a.tgt)
  intro a
  apply hom_eq (pre_point p q a.src) (pre_point p q a.tgt)
  intro i l x
  exact congrArg (((q (f.map a.wall)).val (susp i)).app (m := l))
    (String.bead_map (p := m) (x := i) (b := a) p.onNerve x)

theorem FibreCover.pulls {p : Strict f X Y} (s : FibreCover p) {K : C → Pre (theta n)}
    (q : Recognition.Family Y K) (r : Covers Y q) : Covers X (pre p q) := by
  induction p with
  | last p =>
    intro a
    exact ⟨(r _).1.comp (s a).1,(r _).2.comp (s a).2⟩
  | step m p ih =>
    refine ⟨?_,(pre_inner p q).mpr (ih s.2 (individual q) r.2)⟩
    intro a y
    obtain ⟨v,t⟩ := r.1 _ y
    obtain ⟨x,rfl⟩ := s.1 a v
    exact ⟨x,(congrArg (ob _).cls (pre_point p q x)).trans t⟩

theorem FibreCover.recursive {p : Strict f X Y} (s : FibreCover p)
    (r : Y.Recursive) : X.Recursive :=
  (Recognition.recognize (fun a => Y.complete (f.map a)) (fun a => Recognition.truncated r (f.map a))
    (s.pulls Y.label (Recognition.canonical r))).recursive

end
end WeakUnits.Cells.Native.Tower.Strict
