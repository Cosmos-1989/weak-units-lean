module
public import WeakUnits.UniversalThree
public import WeakUnits.PastingNerve

@[expose] public section

/-!
# Edge words in a directed graph

The empty word is based at a specified vertex. A cut of a valid
word has a unique middle vertex. These facts allow all results about
positive replacements to be restricted to arbitrary object sets.
-/
namespace WeakUnits.Rewriting
variable {E : Type}

structure Incidence (E : Type) where
  Obj : Type
  src : E → Obj
  dst : E → Obj

namespace Incidence
variable {G : Incidence E}

abbrev graph (G : Incidence E) : Pasting.Graph := ⟨G.Obj,E,G.src,G.dst⟩

inductive Walk (G : Incidence E) : G.Obj → List E → G.Obj → Prop where
  | nil (x : G.Obj) : Walk G x [] x
  | cons (a : E) {x y : G.Obj} {u : List E} : G.src a = x → Walk G (G.dst a) u y →
      Walk G x (a::u) y

namespace Walk
variable {x y z w : G.Obj} {a : E} {l k : List E}

@[simp] theorem empty : G.Walk x [] y ↔ x = y :=
  ⟨fun h => by cases h; rfl,fun h => h ▸ .nil _⟩

theorem single (G : Incidence E) (a : E) : G.Walk (G.src a) [a] (G.dst a) :=
  .cons _ rfl (.nil _)

theorem parts : G.Walk x (a::l) y ↔ G.src a = x ∧ G.Walk (G.dst a) l y :=
  ⟨fun h => by cases h; constructor <;> assumption,fun h => .cons a h.1 h.2⟩

theorem dst_eq (f : G.Walk x l y) (g : G.Walk x l z) : y = z := by
  induction f with
  | nil => exact empty.mp g
  | cons _ _ _ ih => exact ih (parts.mp g).2

theorem src_eq (f : G.Walk x l y) (g : G.Walk w l y) : x = w := by
  cases f with
  | nil => exact (empty.mp g).symm
  | cons _ h _ => exact h.symm.trans (parts.mp g).1

theorem endpoints (f : G.Walk x l y) (g : G.Walk w l z) (n : l ≠ []) : x = w ∧ y = z := by
  cases f with
  | nil => contradiction
  | cons _ h f => exact ⟨h.symm.trans (parts.mp g).1,f.dst_eq (parts.mp g).2⟩

theorem append (f : G.Walk x l y) (g : G.Walk y k z) : G.Walk x (l ++ k) z := by
  induction f with
  | nil => exact g
  | cons a h _ ih => exact .cons a h (ih g)

theorem split (f : G.Walk x (l ++ k) y) : ∃ z, G.Walk x l z ∧ G.Walk z k y := by
  induction l generalizing x with
  | nil => exact ⟨_,.nil _,f⟩
  | cons a u ih =>
    obtain ⟨t,g⟩ := parts.mp f
    obtain ⟨z,r,s⟩ := ih g
    exact ⟨_,.cons _ t r,s⟩

theorem append_iff : G.Walk x (l ++ k) y ↔ ∃ z, G.Walk x l z ∧ G.Walk z k y :=
  ⟨split,fun ⟨_,a,b⟩ => a.append b⟩

theorem triple {u v : List E} (h : G.Walk x (u ++ l ++ v) y) :
    ∃ i j, G.Walk x u i ∧ G.Walk i l j ∧ G.Walk j v y := by
  obtain ⟨j,a,b⟩ := h.split
  obtain ⟨i,c,d⟩ := a.split
  exact ⟨i,j,c,d,b⟩

end Walk

structure Arrow (G : Incidence E) where
  src : G.Obj
  dst : G.Obj
  word : List E
  walk : G.Walk src word dst

namespace Arrow
variable {p q r : Arrow G}

def id (x : G.Obj) : Arrow G := ⟨x,x,[],.nil _⟩
def edge (G : Incidence E) (a : E) : Arrow G := ⟨_,_,_,Walk.single G a⟩
def comp (p q : Arrow G) (e : p.dst = q.src) : Arrow G :=
  ⟨p.src,q.dst,p.word ++ q.word,p.walk.append (e.symm ▸ q.walk)⟩

theorem ext (s : p.src = q.src) (t : p.dst = q.dst) (u : p.word = q.word) : p = q := by
  cases p; cases q; subst_vars
  simp_all

theorem nonempty_ext (h : p.word ≠ []) (e : p.word = q.word) : p = q := by
  have k := p.walk.endpoints (show G.Walk q.src p.word q.dst from e.symm ▸ q.walk) h
  exact ext k.1 k.2 e

theorem assoc (h : p.dst = q.src) (k : q.dst = r.src) :
    (p.comp q h).comp r k = p.comp (q.comp r k) h := ext rfl rfl (List.append_assoc _ _ _)

theorem left (p : Arrow G) : (id p.src).comp p rfl = p := ext rfl rfl rfl
theorem right (p : Arrow G) : p.comp (id p.dst) rfl = p := ext rfl rfl (List.append_nil _)

end Arrow
end Incidence

variable {P : Rules} {Z : Three P} {G : Incidence P.Edge}

def Incidence.Legal (G : Incidence E) (A : Signature E) :=
  ∀ b, ∃ x y, G.Walk x (A.input b) y ∧ G.Walk x (A.output b) y

theorem Incidence.Legal.sides (h : G.Legal P.sig) (b : P.Box) (x y : G.Obj) :
    G.Walk x (P.input b) y ↔ G.Walk x (P.output b) y := by
  obtain ⟨i,j,s,t⟩ := h b
  constructor
  · intro a
    obtain ⟨rfl,rfl⟩ := a.endpoints s (P.positive b)
    exact t
  intro a
  obtain ⟨rfl,rfl⟩ := a.endpoints t (P.coPositive b)
  exact s

theorem Step.walk (s : Step P) (h : G.Legal P.sig) (x y : G.Obj) :
    G.Walk x s.src y ↔ G.Walk x s.dst y := by
  simp only [src,dst,Incidence.Walk.append_iff,h.sides]

theorem Run.walk {l : History P} {u v : Word P} (t : Run u l v) (h : G.Legal P.sig) (x y : G.Obj) :
    G.Walk x u y ↔ G.Walk x v y := by
  induction t with
  | nil => rfl
  | @cons u v a l e _ ih => rw [e,a.walk h]; exact ih

theorem Cell.walk (a : Cell P) (h : G.Legal P.sig) (x y : G.Obj) :
    G.Walk x a.src y ↔ G.Walk x a.dst y := by
  obtain ⟨p,rfl⟩ := a.rep
  exact p.runs.walk h x y

theorem Incidence.Legal.enlarged (h : G.Legal P.sig) (z : G.Legal Z.shape) :
    G.Legal Z.enlarged.sig := by
  rintro (i|b)
  · exact z i
  · exact h b

end WeakUnits.Rewriting
