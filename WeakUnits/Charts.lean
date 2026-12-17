module
public import WeakUnits.Descent

@[expose] public section

/-!
# Lifting over a diagram of charts

The index of the first vertex determines the chart on which to solve
a lifting problem. We work backwards along a bounded rank, filling
the other faces before the first vertex is introduced. No section of
the projection from the family of presentations is assumed.
-/
namespace WeakUnits.Theta.Descent
open Site CutMaps CutMaps.Nerve
open Pasting (Simp Arrow Sub PartialMap)
variable {C : Cat} {T : Pre C} {X : SetPre C} {A : Part X} {I : Thin}
    {Y : Simp} {U V : Sub Y} {m n : Nat}

/-- Horizontal charts indexed by the live objects. The remaining
indices are available for the comparison to a constant parameter.
A section in the old part can have many preimages in a single chart. -/
structure Charts (A : Part X) (I : Thin) where
  live : I.Obj → Prop
  rank : I.Obj → Nat
  depth : Nat
  bound : ∀ i, live i → rank i < depth
  order : ∀ i j, live i → live j → I.le i j → i = j ∨ rank j < rank i
  src : {i // live i} → SetPre C
  map : ∀ i, NatMap (src i) X
  unique : ∀ i {x} (s t : (src i).obj x), ¬ A.has ((map i).app s) →
    (map i).app s = (map i).app t → s = t
  refine : ∀ i j, I.le i.val j.val → ∀ {x} (t : (src i).obj x),
    ∃ s : (src j).obj x, (map j).app s = (map i).app t

namespace Charts
variable (D : Charts A I)

abbrev Cell := {i // D.live i}

def side (i : D.Cell) : Part (D.src i) where
  has s := A.has ((D.map i).app s)
  stable f s h := by
    rw [(D.map i).natural]
    exact A.stable f h

def index (k : Nat) : Index X I where
  allow s i := A.has s ∨ ∃ p : D.live i, D.rank i < k ∧
    ∃ y, (D.map ⟨i,p⟩).app y = s
  res := by
    rintro x y f _ i (h|⟨p,e,t,rfl⟩)
    · exact .inl (A.stable f h)
    · exact .inr ⟨p,e,_,(D.map ⟨i,p⟩).natural f t⟩

def above (V : Sub Y) (i : D.Cell) : Sub (tube I Y) where
  has t := V.has t.2 ∧ ∀ j, D.live (t.1.app j) ∧ I.le i.val (t.1.app j)
  stable f _ h := ⟨V.stable f h.1,fun j => h.2 ((ordinalOp f).app j)⟩

def shell (U V : Sub Y) (k : Nat) (i : D.Cell) : Sub (tube I Y) where
  has t := (D.above V i).has t ∧ (U.has t.2 ∨ ∀ j, D.rank (t.1.app j) < k)
  stable f _ h := ⟨(D.above V i).stable f h.1,h.2.imp (fun e => U.stable f e)
    (fun e j => e ((ordinalOp f).app j))⟩

theorem incl (U V : Sub Y) (k) (i : D.Cell) :
    Pasting.Below (D.shell U V k i) (D.above V i) := fun _ h => h.1

variable {D} {k : Nat}
    (a : Family T (D.index k) U V) (i : D.Cell)

theorem on_side {x} (s : (D.src i).obj x) (hs : (D.side i).has s)
    (t : (tube I Y).obj n) (h : (D.above V i).has t) :
    (domain (D.index k) U V ((D.map i).app s)).has t :=
  ⟨h.1,.inr fun _ => .inl hs⟩

theorem on_shell {x} (s : (D.src i).obj x)
    (t : (tube I Y).obj n) (h : (D.shell U V k i).has t) :
    (domain (D.index k) U V ((D.map i).app s)).has t := by
  refine ⟨h.1.1,Or.imp_right (fun b j => ?_) h.2⟩
  obtain ⟨p,e⟩ := h.1.2 j
  exact Or.inr ⟨p,b j,D.refine i ⟨_,p⟩ e s⟩

theorem along {x y} (f : C.hom x y) (s : (D.src i).obj y) (t : (tube I Y).obj n) h h' :
    (a.atSec ((D.map i).app ((D.src i).res f s))).val t h =
      (T.act f).app ((a.atSec ((D.map i).app s)).val t h') := by
  have aux (w z : X.obj x) (e : w = z) (p : (domain (D.index k) U V w).has t)
      (q : (domain (D.index k) U V z).has t) :
      (a.atSec w).val t p = (a.atSec z).val t q := by subst z; rfl
  exact (aux _ _ ((D.map i).natural f s) h (restricts _ _ _ f _ t h')).trans
    (a.natural f _ t h')

def outside : Label (D.side i) (power T (D.above V i)) where
  val s e := {
    val t h := (a.atSec ((D.map i).app s)).val t (on_side i s e t h)
    natural f t h := (a.atSec _).natural f t (on_side i s e t h) }
  natural f s e := PartialMap.ext fun t h =>
    along a i f s t (on_side i _ ((D.side i).stable f e) t h) (on_side i s e t h)

def inside : Label (full (D.src i)) (power T (D.shell U V k i)) where
  val s _ := {
    val t h := (a.atSec ((D.map i).app s)).val t (on_shell i s t h)
    natural f t h := (a.atSec _).natural f t (on_shell i s t h) }
  natural f s _ := PartialMap.ext fun t h =>
    along a i f s t (on_shell i _ t h) (on_shell i s t h)

def Coherent (g : Label (full (D.src i)) (power T (D.above V i))) : Prop :=
  g.restr (top (D.side i)) = outside a i ∧
    g.post (test T (D.incl U V k i)) = inside a i

theorem local_extension (h : Exact T (D.side i) (full _)) :
    ∃ g, Coherent a i g :=
  h.choose_spec (D.incl U V k i) (outside a i) (inside a i) rfl

end Charts
end WeakUnits.Theta.Descent
