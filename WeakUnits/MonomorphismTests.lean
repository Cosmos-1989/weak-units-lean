module
public import WeakUnits.PartialDiagonals

@[expose] public section

/-! # Lifting against every injective map of simplicial presheaves from a small family -/
namespace WeakUnits.Theta
open Site SmallObject
open Pasting (Simp Map Arrow HEquiv Homotopy Homotopic KanObject)
noncomputable section
open Classical
variable {C : Cat} {X Y Z T : Pre C} {x y : C.Obj} {n m : Nat}
    {I : Type} {J : I → Test C} {i : I}
namespace Bounded.Monos
open WeakUnits.Rezk.Kan (Chains.Order)
variable {A B : Pre C} {p : Transform X Y} {g : Transform B Y}
def Partial.initial {j : Transform A B} (l : Mono j) (u : Transform A X)
    (e : u.thenMap p = j.thenMap g) : Partial g p where
  graph {x n} t w := ∃ r : (A.obj x).obj n, (j.val x).app r = t ∧ (u.val x).app r = w
  unique := by
    rintro x n t v w ⟨a,rfl,rfl⟩ ⟨b,h,rfl⟩
    exact congrArg (u.val x).app (l _ _ h).symm
  vertical := by
    rintro x m n z t v ⟨a,rfl,rfl⟩
    exact ⟨_,(j.val x).natural z a,(u.val x).natural z a⟩
  horizontal := by
    rintro x y n f t v ⟨a,rfl,rfl⟩
    exact ⟨_,j.natural f a,u.natural f a⟩
  valid := by
    rintro x n t v ⟨a,rfl,rfl⟩
    exact apply_eq e a

/-- One operator in the site and one simplicial operator generate every
restriction of a fixed simplex. The congruence records all their coincidences. -/
theorem enough (k : ∀ c : Panel C, Lifts c.part.incl p) (j : Transform A B) (l : Mono j) :
    Lifts j p := by
  intro u v e
  obtain ⟨a,w,m⟩ := (Partial.initial l u e).maximal
  have h {x n} (z : (B.obj x).obj n) : ∃ y, a.graph z y := by
    obtain ⟨c,s,q,t,rfl⟩ := contains z
    obtain ⟨b,r,g⟩ := k ⟨c,a.pull s⟩ (a.read s) (s.thenMap v) (a.commute s)
    exact ⟨(b.val x).app t,m (a.enlarge s b q r g) (fun h => .inl h) (.inr ⟨t,rfl,rfl⟩)⟩
  let d : Transform B X := {
    val x := ⟨fun z => (h z).choose,fun s z => a.unique (h _).choose_spec
      (a.vertical s (h z).choose_spec)⟩
    natural f z := a.unique (h _).choose_spec (a.horizontal f (h z).choose_spec) }
  exact ⟨d,Transform.ext fun _ _ z => a.unique (h _).choose_spec (w ⟨z,rfl,rfl⟩),
    Transform.ext fun _ _ z => a.valid (h z).choose_spec⟩

end Bounded.Monos
end
end WeakUnits.Theta
