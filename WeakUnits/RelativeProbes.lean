module
public import WeakUnits.PositiveSpineFibration
public import WeakUnits.SuspendedOverlaps

@[expose] public section

/-! # Joint face tests with a common outer boundary -/
namespace WeakUnits.Theta.Positive
open Site Strings Collapse.Wreath
open Pasting (Simp Map KanObject KanFibration TrivialFibration HEquiv Over)
noncomputable section
namespace Globes
variable {C : Cat} {W : Wide C} {P : Space W} {Z K : Simp}
variable {E : Space W.step} {A : Boundary E Z} {n m : Nat} {x y : C.Obj}

/-- Restrictions to compatible families of faces are fibrations.
The projection to Z records all previously fixed outer faces. -/
def Joint (B : Boundary P Z) (R : C.Obj → Prop) :=
  ∀ {I : Type} {D : I → C.Obj} {x : C.Obj} {K : Simp},
    R x → (∀ i, R (D i)) →
    ∀ (f : ∀ i, C.hom (D i) x) (h : ∀ i, W.has (f i))
      (p : Map (P.obj x) K) (b : ∀ i, Map K (P.obj (D i))),
    (∀ {m} (s t : K.obj m), (∀ i, (b i).app s = (b i).app t) → s = t) →
    Probes.Agree f W (P := P) b →
    (∀ {m} (z : K.obj m) i j, (B.proj _).app ((b i).app z) = (B.proj _).app ((b j).app z)) →
    (∀ {m} (z : (P.obj x).obj m) i, (b i).app (p.app z) = (P.act (f i) (h i)).app z) →
    KanFibration p

theorem ground (k : Fibrant P) : Joint (Ran.ground P) (fun _ => True) :=
  fun _ _ f h p b l a _ v => Probes.overlaps f h p b k l a v

open GlobeTest (small faithful)
open Boundary (SpaceEdge)

variable {I : Type} {D : I → C.Obj}

theorem lifted_agreement (f : ∀ i, C.hom (D i) x)
    (b : ∀ i, Map K (E.obj (susp (D i))))
    (a : Probes.Agree f W (P := SpaceEdge E) b)
    (q : ∀ {m} (z : K.obj m) i j, (A.endpoint _).app ((b i).app z) =
      (A.endpoint _).app ((b j).app z)) :
    Probes.Agree (D := fun i => susp (D i)) (fun i => up (f i)) W.step (P := E) b := by
  intro m S z i j r t l k e
  rcases small l.1 with u|⟨y,u⟩
  · subst S
    have eq := congrArg (fun v : Hom (pt C) (susp x) => v.outer.first) e
    have w : r.outer.first = t.outer.first := eq
    have d : r.outer.first ≤ 1 := r.outer.bound 0 _
    rcases Nat.eq_zero_or_pos r.outer.first with h|h
    · obtain rfl : r = source (D i) := point_one h
      obtain rfl : t = source (D j) := point_one (w.symm.trans h)
      exact congrArg Boundary.Pair.left (q z i j)
    have u : r.outer.first = 1 := Nat.le_antisymm d h
    obtain rfl : r = target (D i) := point_one u
    obtain rfl : t = target (D j) := point_one (w.symm.trans u)
    exact congrArg Boundary.Pair.right (q z i j)
  subst S
  obtain ⟨r,lr,rfl⟩ := GlobeTest.horizontal l
  obtain ⟨t,kt,rfl⟩ := GlobeTest.horizontal k
  exact a z i j r t lr kt (faithful ((up_mul r (f i)).symm.trans (e.trans (up_mul t (f j)))))

theorem Joint.suspend {R : Shape C → Prop} (k : Joint A R) :
    Joint A.suspended (fun x => R (susp x)) := by
  intro I D x K h d f g p b l a q v
  exact k (D := fun i => susp (D i)) h d (fun i => up (f i))
    (fun i => up_mem (g i)) p b l (lifted_agreement (A := A) f b a q)
    (fun z i j => congrArg Boundary.Pair.key (q z i j)) v

end Globes
end
end WeakUnits.Theta.Positive
