module
public import WeakUnits.GlobeDiagram
public import WeakUnits.EnrichedYoneda

@[expose] public section

/-! # Computing the Segal core on the category of inert globes -/
namespace WeakUnits.Theta.Positive
open Site
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {C : Cat} {W : Wide C} {n : Nat}

namespace Augmented
variable {S : Support C} {x : C.Obj} (pt : S.globe C.pt)
open Pasting (simplex PartialMap SimpIso)

def probes (x : C.Obj) : Space (disc S pt).arrows where
  obj g := Pasting.discrete {f : C.hom g.val x // S.inert f}
  act f h := ⟨fun p => ⟨C.mul f p.val,S.inert_mul h p.property⟩,fun _ _ => rfl⟩
  ident p := Subtype.ext (C.left p.val)
  comp f g _ _ p := Subtype.ext (C.assoc f g p.val).symm

def read (x : C.Obj) (T : Pre C) :
    Map (mapping (S.core x) T) ((probes pt x).maps (outer pt T)) where
  app a :=
    { val := fun g => ⟨fun t => (a.val t.1.val (S.coreAt t.1.property g.property)).val t.2 trivial,
        fun u t => (a.val _ (S.coreAt t.1.property g.property)).natural u t.2 trivial⟩
      natural := fun {_ h _} f _ t => Pasting.val_eq
        (a.natural f t.1.val (S.coreAt t.1.property h.property)) t.2 trivial }
  natural _ _ := rfl

theorem by_globes {K : SetPre C} {a b : Label (S.core x) K}
    (k : ∀ {g} (f : C.hom g x) (i : S.inert f) (u : S.globe g),
      a.val f (S.coreAt i u) = b.val f (S.coreAt i u)) : a = b := by
  apply Label.ext
  intro t f h
  obtain ⟨g,p,q,u,i,rfl⟩ := (S.core_iff f).mp h
  exact (a.natural p q (S.coreAt i u)).trans ((congrArg (K.res p) (k q i u)).trans
    (b.natural p q (S.coreAt i u)).symm)

def assemble {T : Pre C} (a : ((probes pt x).maps (outer pt T)).obj n) :
    Expansion.Core S x (power T (Pasting.full (simplex n))) where
  val {g} i h u :=
    ⟨fun t _ => (a.val ⟨g,h⟩).app (⟨i,u⟩,t),fun v t _ => (a.val ⟨g,h⟩).natural v (⟨i,u⟩,t)⟩
  res := by
    intro g z i j h k u v f e
    subst i
    apply PartialMap.ext
    intro m t _
    exact a.natural (x := ⟨g,h⟩) (y := ⟨z,k⟩) f (S.inert_cancel v u) (⟨j,v⟩,t)

def ordinaryCore (x : C.Obj) (T : Pre C) :
    SimpIso (mapping (S.core x) T) ((probes pt x).maps (outer pt T)) where
  to := read pt x T
  inv := ⟨fun a => (assemble pt a).label,fun _ _ => rfl⟩
  left a := by_globes fun f i u => (assemble pt ((read pt x T).app a)).read f u i
  right a := Mor.ext fun g _ t =>
    Pasting.val_eq ((assemble pt a).read t.1.val g.property t.1.property) t.2 trivial

end Augmented
end
end WeakUnits.Theta.Positive
