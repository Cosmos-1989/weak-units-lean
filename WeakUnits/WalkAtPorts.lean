module
public import WeakUnits.Walks
public import WeakUnits.ContextSpecification

@[expose] public section

/-! # The object labels at a replacement in an arbitrary directed graph -/

namespace WeakUnits.Rewriting
namespace PortContexts
variable {P : Rules} {A : Signature P.Edge} {E : Type}
    {G : Incidence P.Edge} {i j : G.Obj}

/-- The two paths at a box have the same endpoints. We may know
that they have these endpoints whenever used, before knowing whether
the box occurs at all. -/
def Preserves {E : Type} (G : Incidence E) (A : Signature E) :=
  ∀ b : A.Box, ∀ a c, G.Walk a (A.input b) c ↔ G.Walk a (A.output b) c

def At (G : Incidence P.Edge) (i j : G.Obj) (s : Step P) (a b : G.Obj) :=
  G.Walk i s.left a ∧ G.Walk a (P.input s.rule) b ∧
  G.Walk a (P.output s.rule) b ∧ G.Walk b s.right j

def Typed (G : Incidence P.Edge) (i j : G.Obj) (l : History P) :=
  ∀ s ∈ l, ∃ a b, At G i j s a b ∧ ∀ c d, At G i j s c d → c = a ∧ d = b

theorem endpoints {s : Step P} {a b c d : G.Obj} (x : At G i j s a b) (y : At G i j s c d) :
    c = a ∧ d = b :=
  ⟨y.1.dst_eq x.1,y.2.2.2.src_eq x.2.2.2⟩

theorem placed (k : Preserves G P.sig) {s : Step P} (w : G.Walk i s.src j) :
    G.Walk i s.dst j ∧ ∃ a b, At G i j s a b ∧ ∀ c d, At G i j s c d → c = a ∧ d = b := by
  obtain ⟨a,b,x,m,y⟩ := w.triple
  have h := (k s.rule a b).mp m
  have v : At G i j s a b := ⟨x,m,h,y⟩
  exact ⟨(x.append h).append y,a,b,v,fun _ _ u => endpoints v u⟩

theorem check (k : Preserves G P.sig) {l : History P} {x y : Word P}
    (r : Run x l y) (w : G.Walk i x j) : G.Walk i y j ∧ Typed G i j l := by
  induction r with
  | nil => exact ⟨w,by simp [Typed]⟩
  | @cons x y s l e r ih =>
    subst x
    obtain ⟨t,h⟩ := placed (s := s) k w
    obtain ⟨u,m⟩ := ih t
    refine ⟨u,?_⟩
    intro s' b
    rcases List.mem_cons.mp b with rfl|a
    · exact h
    · exact m s' a

end PortContexts
end WeakUnits.Rewriting
