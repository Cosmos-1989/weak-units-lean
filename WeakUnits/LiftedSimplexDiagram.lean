module
public import WeakUnits.DiagonalKanMaps
public import WeakUnits.PrePullback

@[expose] public section

/-! # The space of lifts of each simplex of a base -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

/-- Over σ : Δ[m] → S the m-th column consists of maps Δ[m] × Δ[k] → E
over σ, with restriction in each variable. -/
abbrev lifts (p : Map E S) := pullback (name S) (boxMap p)
abbrev project (p : Map E S) : Transform (lifts p) (base S) := pullback.fst _ _
abbrev value (p : Map E S) : Transform (lifts p) (box E) := pullback.snd _ _

theorem project_injective {p : Map E S} (k : KanFibration p) : Injective (project p) := by
  intro A B i m w a b e
  obtain ⟨r,l,d⟩ := box_injective k i m w (a.thenMap (value p)) (b.thenMap (name S))
    (Transform.ext fun x _ t => (((a.val x).app t).agree.symm.trans
      (congrArg ((name S).val x).app (SmallObject.apply_eq e t))))
  exact ⟨pullback.lift _ _ b r d.symm, pullback.joint _ _ e.symm l,rfl⟩

abbrev total (q : Transform X (base S)) : Map (diag X) S := diagMap q
abbrev eval (p : Map E S) := take (value p)

theorem eval_over (p : Map E S) :
    (eval p).thenMap p = total (project p) := by
  apply Map.ext
  intro n x
  have e := congrArg (fun f : ((box S).obj n).obj n => f.app (Arrow.ident n,Arrow.ident n))
    x.agree.symm
  exact e.trans (S.ident x.left)

def unit (q : Transform X (base S)) : Transform X (lifts (total q)) :=
  pullback.lift _ _ q (give (identity (diag X))) (by
    apply take_injective
    rw [take_post,take_give]
    exact Map.ext fun x => S.ident ((q.val _).app x))

theorem unit_over (q : Transform X (base S)) :
    (unit q).thenMap (project (total q)) = q := rfl

end Total
end
end WeakUnits.Theta.Bisimplex
