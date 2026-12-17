module
public import WeakUnits.MappingSpace

@[expose] public section

/-! # A trivial fibration has a section and a relative contraction -/
namespace WeakUnits.Pasting
open Cylinder
variable {X Y Z : Simp}

def empty (X : Simp) : Sub X := ⟨fun _ => False,fun _ _ h => h⟩

def Map.partial (p : Map X Y) : PartialMap (full X) Y :=
  ⟨fun t _ => p.app t,fun u t _ => p.natural u t⟩

def PartialMap.global (p : PartialMap (full X) Y) : Map X Y :=
  ⟨fun t => p.val t trivial,fun u t => p.natural u t trivial⟩

def identity (X : Simp) : Map X X := ⟨id,fun _ _ => rfl⟩

theorem Map.ext {f g : Map X Y} (h : ∀ {n} (x : X.obj n), f.app x = g.app x) : f = g := by
  cases f
  cases g
  cases funext fun n => funext (@h n)
  rfl

/-- A homotopy through maps over Y, stationary on the chosen section. -/
structure Contraction (p : Map X Y) where
  sectionMap : Map Y X
  right : ∀ {n} (y : Y.obj n), p.app (sectionMap.app y) = y
  run : ∀ {n}, X.obj n → Arrow n 1 → X.obj n
  natural : ∀ {m n} (u : Arrow m n) (x : X.obj n) t,
    run (X.act u x) (u.comp t) = X.act u (run x t)
  start : ∀ {n} (x : X.obj n), run x (const 0 n) = sectionMap.app (p.app x)
  finish : ∀ {n} (x : X.obj n), run x (const 1 n) = x
  over : ∀ {n} (x : X.obj n) t, p.app (run x t) = p.app x
  fixed : ∀ {n} (y : Y.obj n) t, run (sectionMap.app y) t = sectionMap.app y

namespace TrivialFibration
variable {p : Map X Y}

theorem lift_map (h : TrivialFibration p) (f : Map Z Y) :
    ∃ g : Map Z X, g.thenMap p = f := by
  let u : Below (empty Z) (full Z) := fun _ _ => trivial
  let a : PartialMap (empty Z) X := ⟨fun _ e => False.elim e,fun _ _ e => False.elim e⟩
  obtain ⟨g,_,e⟩ := h u a f.partial (PartialMap.ext fun _ v => False.elim v)
  exact ⟨g.global,congrArg PartialMap.global e⟩

theorem contracts (h : TrivialFibration p) : Nonempty (Contraction p) := by
  obtain ⟨s,r⟩ := h.lift_map (identity Y)
  have e {n} (y : Y.obj n) : p.app (s.app y) = y := congrArg (fun f => Map.app f y) r
  let U := s.range
  let V := full X
  let u : Below U V := fun _ _ => trivial
  let a := (p.thenMap s).partial
  let b := (identity X).partial
  have same : a.restr u = b.restr u := by
    apply PartialMap.ext
    rintro _ _ ⟨y,rfl⟩
    exact congrArg s.app (e y)
  let l := pair u a b same
  let base : PartialMap (body U V) Y :=
    ⟨fun x _ => p.app (pr x),fun f x _ =>
      (congrArg p.app (pr_move f x)).trans (p.natural f _)⟩
  have agree : l.post p = base.restr (incl U V) := by
    apply PartialMap.ext
    rintro _ _ ⟨x,k,rfl|rfl⟩
    · exact (congrArg p.app (zero a b x k)).trans (e _)
    exact congrArg p.app (one u a b same x k)
  obtain ⟨g,j,k⟩ := h (incl U V) l base agree
  let run {n} (x : X.obj n) (t : Arrow n 1) := g.val (Quot.mk (Fold U _) (x,t)) trivial
  have finish {n} (x : X.obj n) : run x (const 1 n) = x :=
    (val_eq j _ (onEnd U 1 (x := x) (V := V) trivial)).trans (one u a b same x trivial)
  refine ⟨s,e,run,fun f x t => g.natural f (Quot.mk (Fold U _) (x,t)) trivial,
    fun x => (val_eq j _ (onEnd U 0 (x := x) (V := V) trivial)).trans
      (zero a b x trivial),finish,fun x t => val_eq k (Quot.mk (Fold U _) (x,t)) trivial,?_⟩
  intro n y t
  exact (g.val_eq trivial trivial (Quot.sound
    (Fold.atBase (U := U) (s.app y) ⟨y,rfl⟩ t (const 1 n)))).trans (finish _)

end TrivialFibration
end WeakUnits.Pasting
