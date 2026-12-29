module
public import WeakUnits.HornCriterion
public import WeakUnits.PartialParameter

@[expose] public section

/-! # Fibrations presented by subobjects of a product -/
namespace WeakUnits.Pasting.Horn.Classifier
open Theta (times)
open Cylinder (const)
noncomputable section
variable {V W : Type} {X Y Z B C T : Simp} {n m k : Nat}

abbrev Family (X Z : Simp) := Sub (times X Z)

def fst (F : Family X Z) : Map F.toSimp X :=
  ⟨fun a => a.val.1,fun _ _ => rfl⟩

def snd (F : Family X Z) : Map F.toSimp Z :=
  ⟨fun a => a.val.2,fun _ _ => rfl⟩

theorem pair_ext {F : Family X Z} {x y : F.toSimp.obj n}
    (e : (fst F).app x = (fst F).app y) (h : (snd F).app x = (snd F).app y) : x = y :=
  Subtype.ext (Prod.ext e h)

def pull (F : Family Y Z) (f : Map X Y) : Family X Z where
  has a := F.has (f.app a.1,a.2)
  stable u a h := by
    change F.has (f.app (X.act u a.1),Z.act u a.2)
    rw [f.natural]
    exact F.stable u h

def project (F : Family Y Z) (f : Map X Y) : Map (pull F f).toSimp F.toSimp :=
  ⟨fun a => ⟨(f.app a.val.1,a.val.2),a.property⟩,
    fun u a => Subtype.ext (Prod.ext (f.natural u a.val.1) rfl)⟩

theorem lifts_pull {F : Family Y Z} {U R : Sub T} {j : Below U R}
    (h : Lifts (fst F) j) (f : Map X Y) : Lifts (fst (pull F f)) j := by
  intro a b e
  have w : (a.post (project F f)).post (fst F) =
      (b.post f).restr j :=
    PartialMap.ext fun x t => congrArg f.app (val_eq e x t)
  obtain ⟨q,r,s⟩ := h _ _ w
  have v {m} (x : T.obj m) (t : R.has x) :
      F.has (f.app (b.val x t),(snd F).app (q.val x t)) := by
    rw [← show (fst F).app (q.val x t) = f.app (b.val x t) from val_eq s x t]
    exact (q.val x t).property
  refine ⟨⟨fun x t => ⟨(b.val x t,(snd F).app (q.val x t)),v x t⟩,
      fun u x t => Subtype.ext (Prod.ext (b.natural u x t)
        (congrArg (snd F).app (q.natural u x t)))⟩,PartialMap.ext ?_,rfl⟩
  intro m x t
  exact Subtype.ext (Prod.ext (val_eq e x t).symm (congrArg (snd F).app (val_eq r x t)))

theorem fills_pull {F : Family Y Z} (h : Fills (fst F)) (f : Map X Y) :
    Fills (fst (pull F f)) :=
  fun n i l k => lifts_pull (h n i l k) f

end
end WeakUnits.Pasting.Horn.Classifier
