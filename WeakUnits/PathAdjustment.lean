module
public import WeakUnits.PathsOnParts
public import WeakUnits.ConeObstruction

@[expose] public section

/-! # Correcting the path on proper factors over fixed generating data -/
namespace WeakUnits.Theta.Site.PathRestriction
open Pasting (Map Simp Arrow KanFibration)
open Pasting.Arc (atEnd)
open Pasting.Fillers (Acyclic)

open Pasting
open Pasting.Arc (border across read)
variable {X Y Z : Simp} {p : Map X Y} {q : Map Y Z}

def point {e : Fin 2 → X.obj 0} {g : Y.obj 1} (t : X.obj 1)
    (u : ∀ i, atEnd t i = e i) (v : p.app t = g) : (Indexed.Extensions p e g).obj 0 :=
  ⟨⟨fun z => (across t).val z.1 trivial,fun f z => (across t).natural f z.1 trivial⟩,
    fun s _ => ⟨fun h => (val_eq (Pasting.Arc.over (Pasting.identity X) e t
      (fun i => (u i).symm)) s h).symm,
      val_eq ((Indexed.image p t).trans (congrArg (@across Y) v)) s trivial⟩⟩

open Pasting.Fillers (terminate)
open Pasting.Fillers.FixedMaps (maps push fibration)

abbrev PathSpace (e : Fin 2 → X.obj 0) := maps (border e)

def disregard (q : Map Y Z) (e : Fin 2 → Y.obj 0) (w : Z.obj 1) :
    Map (Indexed.Extensions q e w) (PathSpace e) where
  app s := ⟨s.val,fun t v => ⟨(s.property t v).1,rfl⟩⟩
  natural _ _ := rfl

abbrev path {e : Fin 2 → X.obj 0} (t : X.obj 1) (u : ∀ j, atEnd t j = e j) :
    (PathSpace e).obj 0 := point (p := terminate X) t u rfl

abbrev project (p : Map X Y) (e : Fin 2 → X.obj 0) :=
  push (Indexed.endpoints p e)

theorem strict (k : KanFibration p) (e : Fin 2 → X.obj 0)
    (g : Y.obj 1) (h : ∀ j, p.app (e j) = atEnd g j)
    (a : (PathSpace e).obj 0)
    (c : (PathSpace (fun j => p.app (e j))).cls ((project p e).app a) =
      (PathSpace (fun j => p.app (e j))).cls (path g (fun j => (h j).symm))) :
    ∃ r : X.obj 1, (∀ j, atEnd r j = e j) ∧ p.app r = g := by
  obtain ⟨b,hb⟩ := Bar.Diagram.Base.solve (fibration (Indexed.endpoints p e) k)
    (x := a) (y := path g (fun j => (h j).symm)) c
  apply Indexed.edge (p := p) (e := e) (g := g)
  exact ⟨b.val,fun t v => ⟨(b.property t v).1,
    congrArg (fun z : (PathSpace (fun j => p.app (e j))).obj 0 => z.val.app (t,v)) hb⟩⟩

/-- Transport a lift of one path to a lift of a specified path, through
    the contractible space of extensions over a common smaller base. -/
theorem correct (k : KanFibration p) (e : Fin 2 → X.obj 0)
    (g : Y.obj 1) (h : ∀ j, p.app (e j) = atEnd g j)
    (c : Acyclic (Indexed.Extensions q (fun j => p.app (e j)) (q.app g)))
    (t : X.obj 1) (u : ∀ j, atEnd t j = e j) (v : q.app (p.app t) = q.app g) :
    ∃ r : X.obj 1, (∀ j, atEnd r j = e j) ∧ p.app r = g := by
  let D := Indexed.Extensions q (fun j => p.app (e j)) (q.app g)
  let s : D.obj 0 := point (p.app t) (fun j =>
    (Pasting.Arc.natural p t j).symm.trans (congrArg p.app (u j))) v
  let b : D.obj 0 := point g (fun j => (h j).symm) rfl
  apply strict k e g h (path t u)
  have i : (project p e).app (path t u) =
      (disregard q _ _).app s :=
    Subtype.ext (Map.ext fun z => p.natural z.1 t)
  rw [i]
  exact congrArg (disregard q _ _).components (Bar.Diagram.Base.unique_component c s b)

end WeakUnits.Theta.Site.PathRestriction
