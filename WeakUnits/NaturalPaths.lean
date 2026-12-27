module
public import WeakUnits.NaturalFillers
public import WeakUnits.EdgeBorder

@[expose] public section

/-! # Natural paths over fixed generator paths and fixed endpoints -/
namespace WeakUnits.Theta.Indexed
open Site Ordinary Bar
open Pasting (Map Simp Arrow PartialMap Sub KanFibration TrivialFibration KanObject HEquiv)
variable {J : Category.{0,0}} {C : Cat} {a b c : J.Obj} {x y z : C.Obj} {m n k : Nat}

variable {L M N : Source J C} {T R S : Target J C} {K : Simp} {U V : Sub K}

open Pasting.Arc (atEnd border across)
open Pasting.Fillers (Acyclic terminate inc)

abbrev Extensions {X Y : Simp} (p : Map X Y) (e : Fin 2 → X.obj 0) (g : Y.obj 1) :=
  Pasting.Fillers.space p (border e) (across g)

theorem endpoints {X Y : Simp} (p : Map X Y) (e : Fin 2 → X.obj 0) :
    (border e).post p = border (fun j => p.app (e j)) := by
  apply PartialMap.ext
  rintro n t (rfl|rfl) <;> exact p.natural _ _

theorem image {X Y : Simp} (p : Map X Y) (w : X.obj 1) :
    (across w).post p = across (p.app w) :=
  PartialMap.ext fun u _ => p.natural u w

theorem edge {X Y : Simp} {p : Map X Y} {e : Fin 2 → X.obj 0} {g : Y.obj 1}
    (a : (Extensions p e g).obj 0) :
    ∃ q, (∀ j, atEnd q j = e j) ∧ p.app q = g := by
  let t : PartialMap (Pasting.full (Pasting.simplex 1)) X :=
    ⟨fun u _ => a.val.app (u,Arrow.drop _),
      fun v u _ => a.val.natural v (u,Arrow.drop _)⟩
  have l : t.restr Pasting.Arc.inc = border e :=
    PartialMap.ext fun u h => (a.property u (Arrow.drop _)).1 h
  have r : t.post p = across g := PartialMap.ext fun u _ => (a.property u (Arrow.drop _)).2
  exact ⟨_,Pasting.Arc.read_end l,Pasting.Arc.read_over r⟩

/-- Lemma 12.1. The input for each arrow is the conclusion of the path
theorem for the indicated source and target with these exact data. -/
theorem natural_paths_split (i : SourceMap L M) (e : Fin 2 → (maps M T).obj 0)
    (g : (maps L T).obj 1) (h : T.Splitting)
    (ends : ∀ j, (project i T).app (e j) = atEnd g j)
    (local_paths : ∀ {a b} (f : J.Hom a b),
      Acyclic (Extensions (along (i.val b) (T.obj a))
        (fun j => (cross M T f).app (e j)) ((cross L T f).app g))) :
    (∃ q : (maps M T).obj 1, (∀ j, atEnd q j = e j) ∧ (project i T).app q = g) ∧
    Nonempty (Pasting.Contraction (terminate (Extensions (project i T) e g))) := by
  have k : Acyclic (Extensions (project i T) e g) := by
    apply natural_split i (border e) (across g) h (Pasting.Arc.over _ _ _ ends)
    intro a b f
    rw [endpoints,image]
    exact local_paths f
  exact ⟨edge (Classical.choice k.point),k.contraction⟩

theorem natural_paths (i : SourceMap L M) (e : Fin 2 → (maps M T).obj 0)
    (g : (maps L T).obj 1) (h : Injective T)
    (ends : ∀ j, (project i T).app (e j) = atEnd g j)
    (local_paths : ∀ {a b} (f : J.Hom a b),
      Acyclic (Extensions (along (i.val b) (T.obj a))
        (fun j => (cross M T f).app (e j)) ((cross L T f).app g))) :
    (∃ q : (maps M T).obj 1, (∀ j, atEnd q j = e j) ∧ (project i T).app q = g) ∧
    Nonempty (Pasting.Contraction (terminate (Extensions (project i T) e g))) := by
  exact natural_paths_split i e g (Classical.choice (Target.splits h)) ends local_paths

end WeakUnits.Theta.Indexed
