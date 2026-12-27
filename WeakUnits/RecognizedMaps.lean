module
public import WeakUnits.TowerRecognition

@[expose] public section

/-! # Naturality for commuting diagrams of labellings -/
namespace WeakUnits.Cells.Native.Recognition
open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
noncomputable section
open Labels (FamilyOf atoms down entry ClassOf Correct point cell inner room)
open Outer (CompleteSegal ob)
open Disks (globes pair)
variable {B : Type} {n d w : Nat} {S : Signature B d w} {A : Layer S}
    {h : d < w} {a : B}

open Labels.Joint (individual Dense)
open Rect.Multi (Top)
variable {U : Tower w S n} {Y : B → Pre (theta n)}

variable {C : Type} {S' : Signature C d w} {V : Tower w S' n} {Z : C → Pre (theta n)}
    {f : FaceMap S S'} {q : Family U Y} {p : Family V Z}
    (m : Tower.Strict f U V) (g : ∀ a, Transform (Y a) (Z (f.map a)))
    (e : ∀ a, (q a).seq (arrow (site n) (g a)) = (m.onNerve.mor a).seq (p (f.map a)))

include e

theorem fixed_map (a) (D : Disks.Pair n) (s : (U.system.atShape D.high).X a)
    (u : Fixed D (q a) s) : Fixed D (p (f.map a)) ((m.onNerve.atShape _).val a s) := by
  have w {R} (t : (U.system.atShape R).X a) :
      ((g a).val R).app (((q a).val R).app (m := 0) t) =
      ((p (f.map a)).val R).app (m := 0) ((m.onNerve.atShape R).val a t) :=
    congrArg (fun l : Mor (U.nerve a) (restrict (site n) (Z (f.map a))) => (Mor.val l R).app (m := 0) t) (e a)
  obtain ⟨v,r,t,l,b,z⟩ := u
  refine ⟨(m.onNerve.atShape _).val a v,?_,((g a).val _).app t,?_,?_,?_⟩
  · exact fun j => (m.onNerve.natural _ (inert_mem n _ (D.faces.embedded j)) s).symm.trans
      (congrArg ((m.onNerve.atShape D.low).val a) (r j))
  · exact (Pasting.Arc.natural _ _ _).symm.trans
      ((congrArg ((g a).val _).app l).trans (w s))
  · exact (Pasting.Arc.natural _ _ _).symm.trans ((congrArg ((g a).val _).app b).trans
      (((g a).natural _ _).trans (congrArg ((Z _).act D.down).app (w v))))
  intro j
  exact ((g a).natural (D.faces.face j) t).symm.trans
    ((congrArg ((g a).val _).app (z j)).trans
      ((((g a).val _).natural (Pasting.Arrow.drop 1) _).trans
        (congrArg (fun x => ((Z _).obj D.low).constant x 1) (w v))))

theorem marked (r : Recognized U q) (s : Recognized V p) : m.Marked :=
  fun a i t u => (s.marks _ i _).mpr (fixed_map m g e a (pair n i) t ((r.marks a i t).mp u))

theorem preserves (r : Recognized U q) (s : Recognized V p) :
    m.Preserves r.recursive s.recursive :=
  (Tower.Strict.preserves_iff _ _ m).mpr (marked m g e r s)

omit e in
theorem commute {P Q : Space (site n)} {M : Marking (globes n) P} {L : Marking (globes n) Q}
    {Y Z : Pre (theta n)} {s : Mor P (restrict (site n) Y)} {t : Mor Q (restrict (site n) Z)}
    (k : CompleteSegal Z) (u : Marking.Hom M L) (g : Transform Y Z)
    (v : Transform (Realization.realize M) Y) (b : Transform (Realization.realize L) Z)
    (a : s.seq (arrow (site n) g) = u.map.seq t)
    (i : (Realization.insert M).seq (arrow (site n) v) = s)
    (j : (Realization.insert L).seq (arrow (site n) b) = t) :
    Realization.Fixed M (v.thenMap g) ((Realization.send u).thenMap b) := by
  apply Realization.unique _ k
  exact (congrArg (fun l => Mor.seq l (arrow (site n) g)) i).trans
    (a.trans ((congrArg u.map.seq j.symm).trans
      (congrArg (fun l => Mor.seq l (arrow (site n) b)) (Realization.natural u).symm)))

theorem natural (k : ∀ a, CompleteSegal (Z a)) (u : m.Marked) (a)
    (v : Transform (U.real a) (Y a)) (b : Transform (V.real (f.map a)) (Z (f.map a)))
    (i : (U.label a).seq (arrow (site n) v) = q a)
    (j : (V.label (f.map a)).seq (arrow (site n) b) = p (f.map a)) :
    Realization.Fixed (U.marks a) (v.thenMap (g a))
      ((Tower.Strict.Marked.action u a).thenMap b) :=
  commute (k _) (Labels.arrowAt u a) (g a) v b (e a) i j

end
end WeakUnits.Cells.Native.Recognition
