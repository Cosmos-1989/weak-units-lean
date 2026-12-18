module
public import WeakUnits.ExpansionLift
public import WeakUnits.RemoveInitial

@[expose] public section

/-! # Reducing active lifting over a globe to the reduced presentations of its total -/
namespace WeakUnits.Theta
open Site
namespace Expansion
variable {C : Cat} {S : Support C} {x y z t g u : C.Obj}

open Collapse
variable {n : Nat} {K L : SetPre (theta n)} {p : NatMap K L}
    {a b : (theta n).Obj} {r : K.obj (topGlobe n).obj}


def OnTotal (p : NatMap K L) (r : K.obj (topGlobe n).obj) :=
  ∀ {y} (s : L.obj y), total (X := L) s = p.app r →
    Lifts p ((topGlobe n).arrow y) r s

def Reduced (p : NatMap K L) :=
  ∀ {x} (s : K.obj x), Nondegenerate (Support.thetaSystem n) K s →
    Nondegenerate (Support.thetaSystem n) L (p.app s)

theorem reflects {s : K.obj a} (h : Nondegenerate (Support.thetaSystem n) L (p.app s)) :
    Nondegenerate (Support.thetaSystem n) K s := fun f g b e =>
  h _ g _ ((p.natural f b).symm.trans (congrArg _ e))

theorem over_globe {t : K.obj a} (g : (Support.thetaSystem n).globe a)
    (h : OnTotal p (total (X := K) t)) : Cartesian (Support.thetaSystem n) p t := by
  intro y f v s e
  have u : total (X := L) s = p.app (total (X := K) t) := by
    rw [← total_active (X := L) s v,e]
    exact (p.natural _ _).symm
  obtain ⟨b,k,l⟩ := h _ u
  have m : total (X := K) (K.res f b) = total (X := K) t :=
    (total_active (X := K) b v).trans k.1
  obtain ⟨j,w⟩ := thetaGlobeSplit n _ g ((topGlobe n).active a)
  have h₁ (x : K.obj a) : K.res j (total (X := K) x) = x := by
    unfold total
    rw [K.comp,w,K.ident]
  exact ⟨b,⟨(h₁ _).symm.trans ((congrArg (K.res j) m).trans (h₁ _)),k.2⟩,
    fun c d => l _ ⟨(total_active (X := K) c v).symm.trans (congrArg (total (X := K)) d.1),d.2⟩⟩

theorem descends (d : Reduced p) {u : K.obj a} {s : L.obj b}
    (h : Nondegenerate (Support.thetaSystem n) L s)
    {f : (theta n).hom a b} (q : Split f) (e : p.app u = L.res f s) :
    ∃ v, K.res f v = u ∧ p.app v = s := by
  obtain ⟨z,g,v,w,k,rfl⟩ := decompose (S := Support.thetaSystem n) (X := K) u
  obtain ⟨rfl,a',b'⟩ := (thetaClosed n).unique w q (d _ k) h ((p.natural _ _).symm.trans e)
  cases eq_of_heq a'
  exact ⟨v,rfl,eq_of_heq b'⟩

theorem total_lift (d : Reduced p)
    (h : ∀ {y} (s : L.obj y), Nondegenerate (Support.thetaSystem n) L s →
      total (X := L) s = p.app r → Lifts p ((topGlobe n).arrow y) r s) :
    OnTotal p r := by
  intro y s e
  obtain ⟨z,g,v,w,k,rfl⟩ := decompose (S := Support.thetaSystem n) (X := L) s
  have a := active_of_split (Support.thetaSystem n) w
  obtain ⟨b,t,l⟩ := h _ k ((total_active (X := L) v a).symm.trans e)
  refine ⟨K.res g b,⟨(total_active (X := K) b a).trans t.1,(p.natural g b).trans (congrArg _ t.2)⟩,?_⟩
  intro m u
  obtain ⟨q,rfl,e⟩ := descends d k w u.2
  exact congrArg _ (l _ ⟨(total_active (X := K) q a).symm.trans u.1,e⟩)
end Expansion
end WeakUnits.Theta
