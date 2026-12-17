module
public import WeakUnits.PowerLevels
public import WeakUnits.TrivialFibrations

@[expose] public section

/-! # Lifting arbitrary horizontal restrictions against vertical trivial inclusions -/
namespace WeakUnits.Pasting
variable {X Y Z : Simp}

def inside (U V : Sub X) : Relative.Terminal.Part V.space where
  holds x := U.has x.val
  stable u _ k := U.stable (Arrow.fromOp u) k

def KanFibration (p : Map Y Z) : Prop :=
  ∀ {X : Simp} {U V : Sub X} (i : Below U V), Vertical.Anodyne (inside U V) → Lifts p i

def KanObject (Y : Simp) : Prop :=
  ∀ {X : Simp} {U V : Sub X} (i : Below U V), Vertical.Anodyne (inside U V) →
    ∀ a : PartialMap U Y, ∃ b : PartialMap V Y, b.restr i = a

theorem TrivialFibration.kan {p : Map Y Z} (h : TrivialFibration p) : KanFibration p :=
  fun i _ => h i

theorem KanFibration.domain {p : Map Y Z} (h : KanFibration p) (k : KanObject Z) : KanObject Y := by
  intro X U V i u a
  obtain ⟨b,j⟩ := k i u (a.post p)
  obtain ⟨q,r,_⟩ := h i u a b j.symm
  exact ⟨q,r⟩

end WeakUnits.Pasting

namespace WeakUnits.Theta.Site.Cross
open Pasting (Sub Simp PartialMap)
variable {C : Cat} {T : Pre C} {X : SetPre C} {A B : Part X}
    {P : Simp} {U V : Sub P} {x : C.Obj} {n : Nat}

def small (A : Part X) (U V : Sub P) (s : X.obj x) : Sub P where
  has t := (A.has s ∧ V.has t) ∨ U.has t
  stable f _ h := h.imp (fun g => ⟨g.1,V.stable f g.2⟩) (U.stable f)

def start (A B : Part X) (U V : Sub P) : Variable B.asPre P where
  space s := small A U V s.val
  grow := by
    intro x y f s n t k
    exact k.imp_left (fun g => ⟨A.stable f g.1,g.2⟩)

theorem incl (A B : Part X) (i : Pasting.Below U V) :
    (start A B U V).Le (Moving.cylinder B V) :=
  by
    intro x s n t k
    exact k.elim And.right (i t)

theorem testAt (u : Vertical.Anodyne (Pasting.inside U V)) (s : B.asPre.obj x) :
    Vertical.Anodyne ((start A B U V).part (Moving.cylinder B V) s) := by
  by_cases h : A.has s.val
  · intro _ a
    let k {n} (t : V.space.obj n) : (small A U V s.val).has t.val := .inl ⟨h,t.property⟩
    exact ⟨fun t => a.val t (.inl (k t.1)),fun f t => a.nat f t _,fun _ _ => rfl⟩
  apply Vertical.Anodyne.change u
  intro n t
  exact ⟨Or.inr,fun l => l.resolve_left (fun g => h g.1)⟩

variable (a : Label A (power T V)) (b : Label B (power T U))
    {i : Pasting.Below U V} {h : Below A B} (e : a.post (test T i) = b.restr h)

noncomputable def val (s : B.asPre.obj x) (t : P.obj n) (g : (small A U V s.val).has t) :
    (T.obj x).obj n := by
  classical
  exact if k : A.has s.val ∧ V.has t then (a.val _ k.1).val t k.2
    else (b.val _ s.property).val t (g.resolve_left k)

theorem first (s : B.asPre.obj x) (t : P.obj n) (k : A.has s.val) (u : V.has t) :
    val a b s t (.inl ⟨k,u⟩) = (a.val _ k).val t u := by
  unfold val
  exact dite_eq_left ⟨k,u⟩

include e in
theorem second (s : B.asPre.obj x) (t : P.obj n) (u : U.has t) :
    val a b s t (.inr u) = (b.val _ s.property).val t u := by
  by_cases k : A.has s.val ∧ V.has t
  · exact (first a b s t k.1 k.2).trans
      (congrArg (fun p => PartialMap.val p t u) (Label.at_eq e s.val k.1))
  unfold val
  exact dite_eq_right k

noncomputable def family (e : a.post (test T i) = b.restr h) :
    Variable.Family (start A B U V) T where
  atSec s := {
    val := val a b s
    natural := by
      intro m n f t g
      rcases g with ⟨k,u⟩|u
      · exact (first a b s _ k (V.stable f u)).trans (((a.val _ k).natural f t u).trans
          (congrArg _ (first a b s t k u).symm))
      exact (second a b e s _ (U.stable f u)).trans (((b.val _ s.property).natural f t u).trans
        (congrArg _ (second a b e s t u).symm)) }
  natural := by
    intro x y n f s t g
    let r := B.asPre.res f s
    rcases g with ⟨k,u⟩|u
    · exact (first a b r t (A.stable f k) u).trans
        ((congrArg (fun p => PartialMap.val p t u) (a.natural f _ k)).trans
          (congrArg _ (first a b s t k u).symm))
    exact (second a b e r t u).trans
      ((congrArg (fun p => PartialMap.val p t u) (b.natural f _ s.property)).trans
        (congrArg _ (second a b e s t u).symm))

theorem lift (fib : InjectiveFibrant T) (h : Below A B) (i : Pasting.Below U V)
    (u : Vertical.Anodyne (Pasting.inside U V)) : Lifts (test T i) h := by
  intro a b e
  obtain ⟨d,k⟩ := Variable.lift (incl A B i) (fun s => testAt u s) fib (family a b e)
  let l : Label B (power T V) :=
    ⟨fun s g => d.atSec ⟨s,g⟩,fun f s g => PartialMap.ext fun t u => d.natural f ⟨s,g⟩ t u⟩
  refine ⟨l,Label.ext ?_,Label.ext ?_⟩
  · intro x s g
    exact PartialMap.ext fun t v => (k ⟨s,h s g⟩ t (.inl ⟨g,v⟩) v).trans (first a b _ t g v)
  intro x s g
  exact PartialMap.ext fun t v => (k ⟨s,g⟩ t (.inr v) (i t v)).trans (second a b e _ t v)

theorem fibration (fib : InjectiveFibrant T) (h : Below A B) :
    Pasting.KanFibration (restrictMap T h) :=
  fun i u => (Mapping.lifts T h i).mpr (lift fib h i u)

end WeakUnits.Theta.Site.Cross
