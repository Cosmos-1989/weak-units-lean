module
public import WeakUnits.GraphTranslation

@[expose] public section

/-! # Inverting the pair of short edges and restricting it to a fixed first input -/
namespace WeakUnits.Pasting
open Theta (times)
open Cylinder (const)
variable {K L X Y Z : Simp} {U V W : Sub K} {n m k : Nat}

variable {A B C D : Simp}
open Theta.Site (simplexMap)

namespace Translation
open Arc (fibre)
open Coordinates (joint)
variable {p : Map X A} {q r : Map X B} {u v : A.obj 0}

noncomputable section
variable (l : TrivialFibration (joint p q)) (u : A.obj 0)

def choose : Map B X := (joint (hold B u) (identity B)).thenMap
  (Classical.choice (TrivialFibration.contracts l)).sectionMap

theorem recovers (x : B.obj n) :
    (joint p q).app ((choose l u).app x) = (A.constant u n,x) :=
  (Classical.choice (TrivialFibration.contracts l)).right _

theorem adjust (s : Map K X) (e : Homotopic (s.thenMap p) (hold K u)) :
    Homotopic s ((s.thenMap q).thenMap (choose l u)) := by
  apply cancel (.of_trivial l)
  exact (paired e (s.thenMap q)).trans (.of_eq
    (Map.ext fun t => (recovers l u (q.app (s.app t))).symm))

theorem action (h : Test p q r u) : HEquiv ((choose l u).thenMap r) := by
  obtain ⟨K,s,d,a,b⟩ := h
  exact (section_iff p q r l (hold B u) s (choose l u) a
    (HEquiv.transport (.of_eq (Map.ext fun t => (congrArg Prod.snd (recovers l u t)).symm))
      (Coordinates.identity B)) d
    (.of_eq (Map.ext fun t => congrArg Prod.fst (recovers l u t)))).mp b

include l in
theorem restricted (h : Test p q r u) : HEquiv ((fibre p u).incl.thenMap r) := by
  obtain ⟨K,s,d,a,b⟩ := h
  exact (section_iff p q r l (hold B u) s (fibre p u).incl a
    (.of_trivial (Theta.Positive.Unital.Extension.Pin.joint_fibre l u)) d
    (.of_eq (Map.ext fun t => t.property))).mp b

theorem point_action (t : X.obj 0) (e : A.cls (p.app t) = A.cls u) :
    B.cls (r.app t) = B.cls (r.app ((choose l u).app (q.app t))) := by
  have c : Homotopic ((hold X t).thenMap p) (hold X u) :=
    (Homotopic.of_eq (hold_apply t p)).trans (hold_path _ e)
  have d := (adjust l u _ c).vertices t
  have s : (hold X t).app t = t := X.constant_zero _
  change X.cls ((hold X t).app t) = X.cls ((choose l u).app (q.app ((hold X t).app t))) at d
  rw [s] at d
  exact congrArg r.components d

include l in
theorem reflects (h : Test p q r u) (t y : X.obj 0)
    (a : A.cls (p.app t) = A.cls u) (b : A.cls (p.app y) = A.cls u) :
    B.cls (q.app t) = B.cls (q.app y) ↔ B.cls (r.app t) = B.cls (r.app y) := by
  rw [point_action (r := r) l u t a,point_action (r := r) l u y b]
  exact ⟨fun e => congrArg ((choose l u).thenMap r).components e,(action l u h).one⟩

end

end Translation
end WeakUnits.Pasting
