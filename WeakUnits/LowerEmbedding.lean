module
public import WeakUnits.BijectiveSites

@[expose] public section

/-! # The lower shape inclusion is a full embedding on objects and all arrows -/
namespace WeakUnits.Theta.Positive.PureSite
open Site Strings Collapse Rect
open Pasting (Arrow Simp Map TrivialFibration KanObject HEquiv)
noncomputable section
variable {n : Nat} {x y z : (theta n).Obj}


namespace Lower
open Reduction (top)

variable {C D : Cat}

structure Embedding (F : Theta.Fun C D) : Prop where
  injective : Function.Injective F.obj
  faithful : ∀ {x y}, Function.Injective (@F.map x y)
  full : ∀ {x y} (f : D.hom (F.obj x) (F.obj y)), ∃ g, F.map g = f

theorem slots {F : Theta.Fun C D} (e : Embedding F) : Embedding F.slots where
  injective := by
    rintro ⟨m,u⟩ ⟨n,v⟩ h
    obtain ⟨rfl,w⟩ := Shape.mk.inj h
    apply congrArg (Shape.mk _)
    exact funext fun i => e.injective (congrFun (eq_of_heq w) i)
  faithful := by
    rintro x y ⟨a,p⟩ ⟨b,q⟩ h
    obtain ⟨rfl,w⟩ := Hom.mk.inj h
    refine Hom.ext rfl ?_
    intro i j u v
    exact e.faithful (congrFun (congrFun (congrFun (eq_of_heq w) i) j) u)
  full := by
    intro x y f
    let g : Hom x y := ⟨@Hom.outer D (F.onShape x) (F.onShape y) f,fun i j h =>
      (e.full (x := x.slot i) (y := y.slot j) (Hom.inner f i j h)).choose⟩
    exact ⟨g,Hom.ext rfl (fun i j h _ => (e.full (x := x.slot i) (y := y.slot j) (Hom.inner f i j h)).choose_spec)⟩

theorem embedding (n : Nat) : Embedding (Reduction.top n).i := by
  induction n with
  | zero =>
    refine ⟨fun _ _ _ => Subsingleton.elim (α := Unit) _ _,?_,?_⟩
    · intro x y f g _
      exact Subsingleton.elim (α := Unit) _ _
    intro x y f
    exact ⟨(),((theta 1).unique _).trans ((theta 1).unique f).symm⟩
  | succ n ih => exact slots ih

theorem positive (n : Nat) {x y} (f : (theta n).hom x y) :
    (site (n+1)).has ((Reduction.top n).i.map f) ↔ (site n).has f := by
  induction n with
  | zero => exact iff_of_true ((site 1).unit _) trivial
  | succ n ih =>
    refine ⟨fun h => ⟨h.1,fun i j v => (ih (Hom.inner f i j v)).mp (h.2 i j v)⟩,
      fun h => ⟨h.1,fun i j v => (ih (Hom.inner f i j v)).mpr (h.2 i j v)⟩⟩

theorem leaf (n : Nat) (x : (theta n).Obj) (d : Nat) :
    maximal (n+1) ((Reduction.top n).i.obj x) d ↔ maximal n x d := by
  induction n generalizing d with
  | zero =>
    constructor
    · rintro (⟨_,e⟩|⟨i,_⟩)
      · exact e
      exact Fin.elim0 i
    exact fun e => .inl ⟨rfl,e⟩
  | succ n ih =>
    constructor
    · rintro (h|⟨i,m,t,e⟩)
      · exact .inl h
      exact .inr ⟨i,m,(ih (Shape.slot x i) m).mp t,e⟩
    rintro (h|⟨i,m,t,e⟩)
    · exact .inl h
    exact .inr ⟨i,m,(ih (Shape.slot x i) m).mpr t,e⟩

theorem pure_iff (n : Nat) (x : (theta n).Obj) :
    Pure (n+1) ((Reduction.top n).i.obj x) ↔ Pure n x := by
  unfold Rect.Pure
  simp only [leaf]

end Lower

end
end WeakUnits.Theta.Positive.PureSite
