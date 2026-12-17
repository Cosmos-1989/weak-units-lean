module
public import WeakUnits.AntichainCube

@[expose] public section

/-! # Evaluation and uniqueness of the cube of a discrete three-arrow -/
namespace WeakUnits.Rewriting
open Marked

variable {P : Rules} {Z : Three P} {I J : Type}

def Enumerates (p : List I) := p.Nodup ∧ ∀ i, i ∈ p

theorem Enumerates.perm {p q : List I} (a : Enumerates p) (b : Enumerates q) : p.Perm q :=
  (List.perm_ext_iff_of_nodup a.1 b.1).mpr fun i => iff_of_true (a.2 i) (b.2 i)

theorem Enumerates.transfer {p q : List I} (a : Enumerates p) (b : p.Perm q) : Enumerates q :=
  ⟨b.nodup a.1,fun i => b.mem_iff.mp (a.2 i)⟩

def Cell3.Discrete (a : Cell3 Z) := ∀ l, a.Presents l → Marked.Discrete l

theorem Cell3.discrete_iff (p : Path3 Z) : (ofPath p).Discrete ↔ Marked.Discrete p.steps :=
  ⟨fun h => h _ ⟨p,rfl,rfl⟩,fun h _ k => h.exchange (presents_iff.mp k)⟩

namespace Cube

variable (C : Cube Z I) {p q : List I}

include C in
theorem lists : ∃ p : List I, Enumerates p := by
  obtain ⟨u,_,n⟩ := C.ctx.valid
  exact ⟨holes u.steps,n⟩

noncomputable def listing : List I := C.lists.choose

theorem enumerates : Enumerates C.listing := C.lists.choose_spec

variable [DecidableEq I]

noncomputable def path (p : List I) (h : Enumerates p) : Path3 Z where
  src := C.vertex zero
  dst := C.vertex one
  steps := plain (C.script zero p)
  runs := by
    have t := C.runs (s := zero) h.1 (fun _ _ => rfl)
    rw [done_all h.2] at t
    exact t

noncomputable def eval : Cell3 Z := Cell3.ofPath (C.path _ C.enumerates)

@[simp] theorem src_eval : C.eval.src = C.vertex zero := rfl
@[simp] theorem dst_eval : C.eval.dst = C.vertex one := rfl

theorem eval_path (h : Enumerates p) : C.eval = Cell3.ofPath (C.path p h) :=
  Cell3.eq.mpr ⟨rfl,(C.shuffle C.enumerates.1 (C.enumerates.perm h)).forget⟩

theorem eval_iff {r : Path3 Z} (h : Enumerates p) :
    C.eval = Cell3.ofPath r ↔ C.vertex zero = r.src ∧ Exchange3 (plain (C.script zero p)) r.steps := by
  rw [C.eval_path h,Cell3.eq]; rfl

theorem free (n : p.Nodup) : Free (C.script zero p) := by
  intro w u
  rw [labels_script] at u
  exact ⟨_,C.shuffle n u,C.labels_script _ _⟩

theorem discrete : C.eval.Discrete := by
  apply (Cell3.discrete_iff _).mpr
  apply (Marked.discrete_iff _).mpr
  apply (C.free C.enumerates.1).of_plain
  · rw [labels_script]; exact C.enumerates.1
  · rw [labels_script]; exact C.enumerates.2
  · exact (plain_number _).symm

theorem initial (h : Enumerates p) : Initial (C.script zero p) (C.edge zero) := by
  intro i
  obtain ⟨r,k⟩ := bring (h.2 i)
  exact ⟨_,C.shuffle h.1 k⟩

omit [DecidableEq I] in
theorem ext_at {T : Cube Z I} {s : I → Bool} (v : C.vertex s = T.vertex s)
    (e : ∀ i, C.edge s i = T.edge s i) : C = T := by
  obtain ⟨D,k⟩ := Board.exists_state (T.vertex s)
  exact unique_corner (v.trans k.symm) k.symm e

theorem by_script {T : Cube Z I} (v : C.vertex zero = T.vertex zero)
    (h : Enumerates p) (k : Enumerates q) (r : Reach (C.script zero p) (T.script zero q)) :
    C = T := by
  apply C.ext_at v
  intro i
  obtain ⟨u,a⟩ := C.initial h i
  obtain ⟨w,b⟩ := T.initial k i
  exact first_unique (by rw [labels_script]; exact h.1) a (r.trans b)

end Cube

namespace Marked
open Cube

variable [DecidableEq I] {s : Script Z I} {x y : Cell P}

theorem Free.reconstruct (h : Free s) (l : Enumerates (labels s)) (m : Run3 x (plain s) y) :
    ∃ C : Cube Z I, C.vertex zero = x ∧ s = C.script zero (labels s) ∧
      ∀ T : Cube Z I, T.vertex zero = x → s = T.script zero (labels s) → T = C := by
  obtain ⟨f,g⟩ := h.initial l.2
  obtain ⟨C,v,e,_⟩ := assemble x f zero (g.incident m) (fun _ _ n => g.pairs l.1 h n)
  have i : Initial s (C.edge zero) := (funext e).symm ▸ g
  have u := i.script_eq l.1 h
  refine ⟨C,v,u,fun T w b => T.by_script (w.trans v.symm) l l ?_⟩
  exact (b.symm.trans u) ▸ Reach.refl _

end Marked

theorem Cell3.discrete_cube (p : Path3 Z) :
    (Cell3.ofPath p).Discrete ↔ ∃ C : Cube Z (Fin p.steps.length),
      C.vertex Cube.zero = p.src ∧ number p.steps = C.script Cube.zero (labels (number p.steps)) := by
  constructor
  · intro d
    have h := (Marked.discrete_iff _).mp ((Cell3.discrete_iff p).mp d)
    obtain ⟨C,v,e,_⟩ := h.reconstruct ⟨nd_number _,all_number _⟩
      (x := p.src) (y := p.dst) (by rw [plain_number]; exact p.runs)
    exact ⟨C,v,e⟩
  rintro ⟨C,_,e⟩
  apply (Cell3.discrete_iff _).mpr
  apply (Marked.discrete_iff _).mpr
  exact e.symm ▸ C.free (nd_number p.steps)

theorem Cell3.exists_cube {a : Cell3 Z} (h : a.Discrete) :
    ∃ (n : Nat) (C : Cube Z (Fin n)), C.eval = a := by
  obtain ⟨p,rfl⟩ := a.rep
  obtain ⟨C,v,e⟩ := (discrete_cube p).mp h
  refine ⟨_,C,(C.eval_iff ⟨nd_number p.steps,all_number _⟩).mpr ⟨v,?_⟩⟩
  rw [← e,plain_number]
  exact .refl _

end WeakUnits.Rewriting
