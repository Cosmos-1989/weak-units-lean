module
public import WeakUnits.OverlappingProbes

@[expose] public section

/-! # Lifting simultaneously over two positive faces

Agreement is tested on all their overlaps. This form of the lifting
property is inherited by the hom diagrams with fixed endpoints.
-/
namespace WeakUnits.Theta.Positive.GlobeTest
open Site Strings Collapse.Wreath
open Pasting (Simp Map Arrow PartialMap Sub KanFibration KanObject HEquiv)
open Pasting.Families (pi)
noncomputable section
variable {C : Cat} {W : Wide C} {P Q : Space W}
    {x y z : C.Obj} {n m : Nat} {K : Simp} {U V : Sub K}

def Agrees (P : Space W) (f : Bool → C.hom x y) (u : Bool → (P.obj x).obj n) : Prop :=
  ∀ {z} i j (r s : C.hom z x) (l : W.has r) (k : W.has s),
    C.mul r (f i) = C.mul s (f j) → (P.act r l).app (u i) = (P.act s k).app (u j)

def Lifts (P : Space W) :=
  ∀ {x y : C.Obj} (f : Bool → C.hom x y) (h : ∀ i, W.has (f i))
    {K : Simp} {U V : Sub K} (l : Pasting.Below U V), Vertical.Anodyne (Pasting.inside U V) →
    ∀ (a : PartialMap U (P.obj y)) (b : Bool → PartialMap V (P.obj x)),
      (∀ {m} (t : K.obj m) (g : V.has t), Agrees P f (fun i => (b i).val t g)) →
      (∀ i, a.post (P.act _ (h i)) = (b i).restr l) →
      ∃ c : PartialMap V (P.obj y), c.restr l = a ∧ ∀ i, c.post (P.act _ (h i)) = b i

variable (P) (f : Bool → C.hom x y) (h : ∀ i, W.has (f i))

def matchPair : Sub (pi fun _ : Bool => P.obj x) where
  has t := Agrees P f t
  stable := by
    intro _ _ u t e z i j r s l k g
    exact ((P.act r l).natural u _).trans
      ((congrArg ((P.obj _).act u) (e i j r s l k g)).trans ((P.act s k).natural u _).symm)

def view (i : Bool) : Map (matchPair P f).toSimp (P.obj x) :=
  ⟨fun t => t.val i,fun _ _ => rfl⟩

def both : Map (P.obj y) (matchPair P f).toSimp where
  app t := ⟨fun i => (P.act _ (h i)).app t,fun i j r s l k g =>
    (P.comp r _ l (h i) t).trans ((Probes.action_eq P _ _ g t).trans
      (P.comp s _ k (h j) t).symm)⟩
  natural u t := Subtype.ext (funext fun i => (P.act _ (h i)).natural u t)

theorem both_kan (k : Fibrant P) : KanFibration (both P f h) :=
  Probes.overlaps (D := fun _ : Bool => x) f h (both P f h) (view P f) k
    (fun _ _ e => Subtype.ext (funext e)) (fun t => t.property) (fun _ _ => rfl)

theorem lifts (k : Fibrant P) : Lifts P := by
  intro x y f h K U V l w a b e r
  let u : PartialMap V (matchPair P f).toSimp :=
    ⟨fun t q => ⟨fun i => (b i).val t q,e _ _⟩,
      fun g t q => Subtype.ext (funext fun i => (b i).natural g t q)⟩
  obtain ⟨v,m,p⟩ := both_kan P f h k l w a u
    (PartialMap.ext fun t q => Subtype.ext (funext fun i => Pasting.val_eq (r i) t q))
  exact ⟨v,m,fun i => PartialMap.ext fun t q =>
    congrArg (fun z => (view P f i).app z) (Pasting.val_eq p t q)⟩

end
end WeakUnits.Theta.Positive.GlobeTest
