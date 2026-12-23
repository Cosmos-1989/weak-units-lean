module
public import WeakUnits.SiteAttachment
public import WeakUnits.LabelSpace

@[expose] public section

/-! # Mapping out of a family of globes attached along their boundaries -/
namespace WeakUnits.Theta.Site
open Pasting (Simp Map Sub PartialMap Arrow KanFibration)
variable {C : Cat} {P : SetPre C} {A B : Part P} {z : C.Obj} {U : Part (yo z)} {I : Type}
  {Y : Pre C} {m n k : Nat}

abbrev Globes (A B : Part P) {z : C.Obj} (U : Part (yo z)) (I : Type) :=
  Attachment A B (fun _ : I => yo z) (fun _ => U)

namespace Globes
variable (D : Globes A B U I)

def slot (Y : Pre C) (i : I) : Map (space B Y) (Y.obj z) where
  app t := t.val _ (D.land i (C.unit z))
  natural _ _ := rfl

def rim (Y : Pre C) (i : I) : Map (space A Y) (space U Y) where
  app t := ⟨fun f k => t.val _ ((D.boundary i f).mpr k),
    fun g f k => (t.congr _ (A.stable g ((D.boundary i f).mpr k))
      ((D.atCell i).natural g f)).trans (t.natural g _ _)⟩
  natural _ _ := rfl

theorem value (t : (space B Y).obj n) (i : I) {x} (f : C.hom x z) :
    (Y.act f).app ((slot D Y i).app t) = t.val _ (D.land i f) :=
  (t.natural f _ (D.land i (C.unit z))).symm.trans (t.congr _ _ ((D.atCell i).yoneda f))

theorem square (t : (space B Y).obj n) (i : I) :
    (evaluate Y U).app ((slot D Y i).app t) =
      (rim D Y i).app ((select Y D.old).app t) :=
  Label.ext fun f _ => value D t i f

theorem ext {s t : (space B Y).obj n}
    (e : (select Y D.old).app s = (select Y D.old).app t)
    (u : ∀ i, (slot D Y i).app s = (slot D Y i).app t) : s = t := by
  apply Label.ext
  intro x f h
  by_cases a : A.has f
  · exact Label.at_eq e f a
  obtain ⟨i,g,rfl⟩ := D.cover f h a
  exact (value D s i g).symm.trans
    ((congrArg (Y.act g).app (u i)).trans (value D t i g))

theorem join (s : (space A Y).obj n) (f : I → (Y.obj z).obj n)
    (h : ∀ i, (evaluate Y U).app (f i) = (rim D Y i).app s) :
    ∃ t : (space B Y).obj n, (select Y D.old).app t = s ∧
      ∀ i, (slot D Y i).app t = f i := by
  obtain ⟨t,l,_⟩ := D.pushout s (fun i => (yoneda (Y.level n) (f i)).label)
    (fun i g k => Label.at_eq (h i).symm g k)
  exact ⟨t,l.1,fun i => (l.2 i (C.unit z)).trans (Y.ident (f i))⟩

end Globes
end WeakUnits.Theta.Site
