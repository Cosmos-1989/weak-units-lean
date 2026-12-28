module
public import WeakUnits.PairedHomSpaces
public import WeakUnits.PullCoverage
public import WeakUnits.TowerProduct
public import WeakUnits.TranslationsOnClasses

@[expose] public section

/-! # The paired label and object components of the product -/

namespace WeakUnits.Cells.Native.Tower.Tensor
noncomputable section
open Coord
variable {B C D : Type} {d n w : Nat}
    {S : Signature B d w} {T : Signature C d w} {R : Signature D d w}

open Theta Theta.Site Theta.Strings Theta.Collapse.Wreath Theta.Positive
open Outer (CompleteSegal ob)
open Outer.Action (hom)
open Rect.Multi (Top)
open Labels (point inner room)
open Labels.Joint (individual)
open Recognition (Covers)
open Pasting (HEquiv)
open Assembly (binary_complete)
variable {U : Tower w S n} {V : Tower w T n} {Y : B → Pre (theta n)} {Z : C → Pre (theta n)}
    (f : FaceMap R S) (g : FaceMap R T)

def label (s : Recognition.Family U Y) (t : Recognition.Family V Z) :
    Recognition.Family (product f g U V).obj (fun a => (Y (f.map a)).prod (Z (g.map a))) :=
  fun a => (Strict.pre (product f g U V).fst s a).pair (Strict.pre (product f g U V).snd t a)

theorem pair_cls {K L : Pasting.Simp} {a b : K.obj 0} {c d : L.obj 0} :
    (Theta.times K L).cls (a,c) = (Theta.times K L).cls (b,d) ↔
    K.cls a = K.cls b ∧ L.cls c = L.cls d := by
  let p : Pasting.Map (Theta.times K L) K := ⟨Prod.fst,fun _ _ => rfl⟩
  let q : Pasting.Map (Theta.times K L) L := ⟨Prod.snd,fun _ _ => rfl⟩
  refine ⟨fun e => ⟨congrArg p.components e,congrArg q.components e⟩,?_⟩
  rintro ⟨u,v⟩
  exact (Pasting.Translation.on_equal c (Pasting.identity _) u).trans
    (Pasting.Translation.on_equal' b (Pasting.identity _) v)

theorem ground {A : Layer S} {L : Layer T}
    {Y : B → Pre (theta 0)} {Z : C → Pre (theta 0)}
    (s : Recognition.Family (.last A) Y) (t : Recognition.Family (.last L) Z)
    (r : Covers _ s) (v : Covers _ t) : Covers _ (label f g s t) := by
  intro a
  constructor
  · rintro ⟨x,y⟩ ⟨u,z⟩ e
    have k := (pair_cls (K := (Y (f.map a)).obj ()) (L := (Z (g.map a)).obj ())
      (a := ((s _).val ()).app x) (b := ((s _).val ()).app u)
      (c := ((t _).val ()).app y) (d := ((t _).val ()).app z)).mp e
    exact Prod.ext ((r _).1 k.1) ((v _).1 k.2)
  intro p
  obtain ⟨⟨x,y⟩,rfl⟩ := Quotient.exists_rep p
  obtain ⟨u,i⟩ := (r (f.map a)).2 (((Y _).obj ()).cls x)
  obtain ⟨z,j⟩ := (v (g.map a)).2 (((Z _).obj ()).cls y)
  exact ⟨(u,z),pair_cls.mpr ⟨i,j⟩⟩

end
end WeakUnits.Cells.Native.Tower.Tensor
