module
public import WeakUnits.DiscreteTarget
public import WeakUnits.NerveExtensionMap

@[expose] public section

/-! # Strict Segal nerves are fibrant as discrete Segal diagrams -/
namespace WeakUnits.Theta
open Site
namespace DiscreteTarget
open Pasting (Arrow Map Simp functions TrivialFibration)
variable {X Y : Simp} {D : Type} {n : Nat}

variable {C : Cat} {S : Support C} {K L M : SetPre C} {A B : Part K}

theorem fibrant (K : SetPre C) : InjectiveFibrant K.const := by
  intro F G a m v b
  have step (x) := extend (D := K.obj x) (m x) (v x) (b.val x)
  let c : Transform G K.const :=
    { val := fun x => (step x).choose
      natural := by
        intro x y n f s
        have eq : (G.act f).thenMap (step x).choose =
            (step y).choose.thenMap (K.const.act f) := by
          refine unique (D := K.obj x) (m y) (v y) ?_
          apply Map.ext
          intro k t
          change (step x).choose.app ((G.act f).app ((a.val y).app t)) =
            (K.const.act f).app ((step y).choose.app ((a.val y).app t))
          rw [← a.natural]
          exact (congrArg (fun p => Map.app p ((F.act f).app t)) (step x).choose_spec).trans
            ((b.natural _ _).trans (congrArg (K.const.act f).app
              (congrArg (fun p => Map.app p t) (step y).choose_spec).symm))
        exact congrArg (fun p => Map.app p s) eq }
  exact ⟨c,Transform.ext fun x _ s => congrArg (fun p => Map.app p s) (step x).choose_spec⟩

theorem segal (k : StrictSegal S K) : SegalFibrant S K.const :=
  ⟨fibrant K,fun x => (exact_mapping _).mp (k x).exact_const⟩

theorem unique_of_trivial {X Y : Pre C} {f : Transform X Y}
    (t : TrivialFibration (f.into K.const)) {a b : Transform Y K.const}
    (e : f.thenMap a = f.thenMap b) : a = b := by
  have h : (Y.maps K.const).cls a.plain = (Y.maps K.const).cls b.plain :=
    TrivialFibration.same t (congrArg Transform.plain e)
  apply Transform.ext
  intro x m s
  let val : Map (Y.maps K.const) (functions (Y.obj x) (K.const.obj x)) :=
    ⟨fun q => q.val x,fun _ _ => rfl⟩
  have q : (functions (Y.obj x) _).cls (point (a.val x)) =
      (functions (Y.obj x) _).cls (point (b.val x)) :=
    congrArg val.components h
  exact congrArg (fun p => Map.app p s) (rigid (D := K.obj x) q)
end DiscreteTarget
end WeakUnits.Theta
