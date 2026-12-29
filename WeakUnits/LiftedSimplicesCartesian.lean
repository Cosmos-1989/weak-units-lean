module
public import WeakUnits.CartesianSectionTest

@[expose] public section

/-! # Lifting a simplex over a Kan fibration is equivalent to lifting a chosen vertex -/
namespace WeakUnits.Theta.Bisimplex
open Site Pasting
noncomputable section
namespace Total
variable {a b c k l m n : Nat} {X Y Z : Pre delta} {A B E K L S : Simp}

variable {p : Map E S}

theorem on_faces (k : KanFibration p) (u : Arrow m n)
    (mi : ∀ k, Function.Injective (@(simplexMap u).app k)) (w : VerticalTest (simplexMap u)) :
    TrivialFibration (comparison (project p) u) := by
  intro K U V j a b e
  let s := b.post (Fork.last _ _)
  let t := b.post (Fork.first _ _)
  have le {d} (x : K.obj d) (h : U.has x) :
      ((lifts p).act u).app (a.val x h) = t.val x (j _ h) :=
    congrArg Fork.Pair.fst (val_eq e x h)
  have re {d} (x : K.obj d) (h : U.has x) :
      (a.val x h).left = s.val x (j _ h) := congrArg Fork.Pair.snd (val_eq e x h)
  have square : (t.post ((value p).val m)).post (Functions.post (simplex m) p) =
      (s.post ((name S).val n)).post (Functions.pre (simplexMap u) S) := by
    apply PartialMap.ext
    intro d x h
    exact (t.val x h).agree.symm.trans ((congrArg ((name S).val m).app (b.val x h).meet).trans
      ((name S).natural u (s.val x h)))
  obtain ⟨g,f,l,r⟩ := corner_lift mi w k j (a.post ((value p).val n)) (t.post ((value p).val m))
    (s.post ((name S).val n)) (PartialMap.ext fun x h => congrArg Pair.right (le x h))
    (PartialMap.ext fun x h => (a.val x h).agree.symm.trans
      (congrArg ((name S).val n).app (re x h))) square
  refine ⟨⟨fun x h => ⟨s.val x h,g.val x h,(val_eq r x h).symm⟩,
    fun v x h => Pair.ext (s.natural v x h) (g.natural v x h)⟩,
    PartialMap.ext fun x h => Pair.ext (re x h).symm (val_eq f x h),
    PartialMap.ext fun x h => Fork.Pair.ext (Pair.ext (b.val x h).meet.symm (val_eq l x h)) rfl⟩

theorem project_cartesian (k : KanFibration p) : Cartesian (project p) :=
  fun _ j => on_faces k _ (vertex_mono j) (vertex_test j)

end Total
end
end WeakUnits.Theta.Bisimplex
