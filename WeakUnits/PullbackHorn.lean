module
public import WeakUnits.TwoStageContraction

@[expose] public section

/-! # Pullback of a horn along any Kan fibration is anodyne -/
namespace WeakUnits.Pasting.Frobenius
open Theta (times)
open Cylinder (const)
open PathObject Horn
open Fillers (inc)
noncomputable section
variable {A B C T E X Y Z : Simp} {U R : Sub T} {n m k : Nat}

theorem lift_path {p : Map E B} (h : Fills p) (i : Fin 2) (a : Map T E) (b : Map T (path B))
    (l : ∀ {m} (x : T.obj m), p.app (a.app x) = run b x (const i m)) :
    ∃ z : Map T (path E), (∀ {m} (x : T.obj m), run z x (const i m) = a.app x) ∧
      ∀ {m} (x : T.obj m) t, p.app (run z x t) = run b x t := by
  let r := Fork.pair (f := p) (g := ev B i) a b l
  obtain ⟨z,e⟩ := TrivialFibration.lift_map (endpoint h i) r
  have eq {m} (x : T.obj m) : (corner p i).app (z.app x) = r.app x :=
    congrArg (fun w => @Map.app T _ w m x) e
  exact ⟨z,fun x => congrArg Fork.Pair.fst (eq x),fun {m} x t =>
    congrArg (fun w : (path B).obj m => w.app (m := m) (t,Arrow.ident m))
      (congrArg Fork.Pair.snd (eq x))⟩

variable {i : Nat} (p : Map E (simplex n))

def back : Map E (path (simplex n)) where
  app x := ⟨fun z => restore (z.2.comp (p.app x)) z.1 i,fun _ _ => rfl⟩
  natural u x := Map.ext fun z => congrArg (fun v => restore (z.2.comp v) z.1 i) (p.natural u x)

def forth (k : i ≤ n) : Map E (path (simplex n)) where
  app x := ⟨fun z => retract (z.2.comp (p.app x)) z.1 k,fun _ _ => rfl⟩
  natural u x := Map.ext fun z => congrArg (fun v => retract (z.2.comp v) z.1 k) (p.natural u x)

def overHorn (i : Nat) : Sub E where
  has x := (horn n i).has (p.app x)
  stable u _ h := Eq.mpr (congrArg (horn n i).has (p.natural u _)) ((horn n i).stable u h)

theorem anodyne_horn (h : Fills p) (l : 0 < n) (k : i ≤ n) :
    Vertical.Anodyne (overHorn p i).asPart := by
  obtain ⟨r,r₁,hr⟩ := lift_path h 1 (identity E) (back (i := i) p) (fun _ => rfl)
  obtain ⟨s,s₀,hs⟩ := lift_path h 0 (r.thenMap (ev E 0)) (forth p k) (fun x => hr x _)
  refine contracted r s r₁ (fun x => (s₀ x).symm) ?_ ?_
  · intro m x
    exact Eq.mpr (congrArg (horn n i).has (hs x _)) (land _ k l)
  intro m x t w
  have z := stays t (show (horn n i).has (p.app x) from w) k
  exact ⟨Eq.mpr (congrArg (horn n i).has (hr x t)) z.2,
    Eq.mpr (congrArg (horn n i).has (hs x t)) z.1⟩

end
end WeakUnits.Pasting.Frobenius
