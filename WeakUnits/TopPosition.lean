module
public import WeakUnits.ComputadGrade

@[expose] public section

/-! # Detecting top positions and the boundary of the globe -/
namespace WeakUnits.Theta
open Site Collapse

def Tall : ∀ n, (theta n).Obj → Prop
  | 0, _ => True
  | n+1, x => ∃ i, Tall n (Shape.slot x i)

theorem top_of_tall (n : Nat) (x : (theta n).Obj) (h : Tall n x)
    (g : (Support.thetaSystem n).globe x) : x = (topGlobe n).obj := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    change Shape (theta n) at x
    rcases x with ⟨m,y⟩
    obtain ⟨i,u⟩ := h
    change Fin m at i
    have hi := i.isLt
    have l : m ≤ 1 := g.1
    obtain rfl : m = 1 := by omega
    have e : y = fun _ => (topGlobe n).obj := by
      funext j
      obtain rfl : i = j := Fin.ext (by omega)
      exact ih _ u (g.2 _)
    cases e
    rfl

theorem missing {n x} {f : (theta n).hom x (topGlobe n).obj}
    (k : (Support.thetaSystem n).inert f) (h : ¬ (Support.thetaSystem n).active f) :
    ¬ Tall n x := by
  intro t
  have g := (Support.thetaSystem n).subglobe k (topGlobe n).globe
  have v := top_of_tall n x t g
  apply h
  rw [(Support.thetaSystem n).active_iff]
  have t := ((Support.thetaSystem n).image_factor ((Support.thetaSystem n).active_id _) k).1
  rw [(theta n).left] at t
  exact congrArg _ (t.trans v)

namespace Grade
variable {n : Nat} {X : SetPre (theta n)} (G : Grade X)

def Located := ∀ {x} (s : X.obj x), ¬ G.lower.has s → Tall n x

theorem boundary (d : G.Located) (s : X.obj (topGlobe n).obj)
    {x} (f : (theta n).hom x (topGlobe n).obj) (u : ¬ (Support.thetaSystem n).active f) :
    G.lower.has (X.res f s) := by
  let S := Support.thetaSystem n
  obtain ⟨y,a,b,ha,hb,rfl⟩ := S.factor f
  have k : ¬ S.active b := fun g => u (S.active_mul ha g)
  rw [← X.comp]
  exact G.lower.stable _ (Classical.byContradiction fun h => missing hb k (d _ h))

theorem reduced (d : G.Located) (s : X.obj (topGlobe n).obj)
    (outside : ¬ G.lower.has s) : Nondegenerate (Support.thetaSystem n) X s := by
  obtain ⟨y,p,b,hp,hb,rfl⟩ := decompose (S := Support.thetaSystem n) (X := X) s
  obtain rfl := top_of_tall n y (d b (fun u => outside (G.lower.stable _ u)))
    (thetaSplitGlobe n hp (topGlobe n).globe)
  have e := thetaGlobeActiveEq n (topGlobe n).globe (active_of_split _ hp)
    ((Support.thetaSystem n).active_id _)
  rw [e,X.ident]
  exact @hb

def generators (d : G.Located) {I : Type} (l : I → X.obj (topGlobe n).obj)
    (inj : Function.Injective l) (out : ∀ i, ¬ G.lower.has (l i)) :
    Generators (Support.thetaSystem n) G.lower I (topGlobe n).obj where
  globe := (topGlobe n).globe
  label := l
  distinct _ _ e := inj e
  nd i := G.reduced d _ (out i)
  outside := out
  boundary i := G.boundary d (l i)

end Grade
end WeakUnits.Theta
