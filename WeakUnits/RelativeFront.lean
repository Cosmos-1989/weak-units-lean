module
public import WeakUnits.DiagramHomotopy

@[expose] public section

/-! # Collapsing the mapping cylinder over a prescribed lower subdiagram -/
namespace WeakUnits.Theta
open Site

open Pasting (Arrow Simp Map simplex)
variable {C : Cat} {X Y Z T : Pre C} {K L M : Simp} {x y : C.Obj} {n m k : Nat}

namespace Positive
open Strings Collapse.Wreath
variable {D : Cat} {W : Wide C} {V : Wide D} {F : Index V W}

variable {P Q R G H : Space W}
open Pasting (KanFibration TrivialFibration KanObject HEquiv Homotopic Homotopy)

namespace Descent
open Pasting.MappingCylinder
variable {L : C.Obj → Prop} {f : Mor P Q}

structure Lower (f : Mor P Q) (L : C.Obj → Prop) : Prop where
  down : ∀ {x y} {a : C.hom x y}, W.has a → L y → L x
  one : ∀ x, L x → ∀ n, Function.Injective (@(f.val x).app n)
  onto : ∀ x, L x → ∀ n, Function.Surjective (@(f.val x).app n)

variable (d : Lower f L)

def allowed (f : Mor P Q) (L : C.Obj → Prop) (x : C.Obj) :
    Pasting.Sub (f.tubeDiagram.obj x) where
  has u := L x ∨ (f.front.val x).range.has u
  stable v _ g := g.imp_right ((f.front.val x).range.stable v)

def floor (d : Lower f L) : Subdiagram f.tubeDiagram where
  obj := allowed f L
  stable := by
    rintro x y n a w u (l|⟨t,rfl⟩)
    · exact .inl (d.down w l)
    exact .inr ⟨(P.act a w).app t,f.front.natural a w t⟩

theorem local_floor (e : f.Weak) : (floor d).embed.Local := by
  apply Subdiagram.localTest
  intro x
  by_cases h : L x
  · intro _ p
    exact ⟨fun t => p.val t (.inl (.inl h)),fun u t => p.nat u t (.inl (.inl h)),fun _ _ => rfl⟩
  apply Vertical.Anodyne.change ((Mor.Weak.local e.front f.front_mono) x)
  exact fun _ => (or_iff_right h).symm

def Matches (f : Mor P Q) (L : C.Obj → Prop) (x : C.Obj)
    (v : (f.tubeDiagram.obj x).obj n) (t : (P.obj x).obj n) :=
  (f.front.val x).app t = v ∨ (L x ∧ (f.val x).app t = (f.retract.val x).app v)

namespace Matches
variable {t s : (P.obj x).obj n} {v : (f.tubeDiagram.obj x).obj n}

theorem proj (h : Matches f L x v t) : (f.val x).app t = (f.retract.val x).app v := by
  rcases h with rfl|k
  · rfl
  exact k.2

include d in
theorem one (h : Matches f L x v t) (k : Matches f L x v s) : t = s := by
  by_cases l : L x
  · exact d.one x l _ (h.proj.trans k.proj.symm)
  exact f.front_mono x n ((h.resolve_right (fun r => l r.1)).trans
    (k.resolve_right (fun r => l r.1)).symm)

include d in
theorem exists_at (p : ((floor d).obj x).has v) : ∃ t, Matches f L x v t := by
  rcases p with l|⟨t,rfl⟩
  · obtain ⟨t,r⟩ := d.onto x l _ ((f.retract.val x).app v)
    exact ⟨t,.inr ⟨l,r⟩⟩
  exact ⟨t,.inl rfl⟩

end Matches
end Descent

end Positive
end WeakUnits.Theta
