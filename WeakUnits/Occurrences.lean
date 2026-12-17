module
public import WeakUnits.Placement

@[expose] public section

/-! # From named holes to actual full occurrences in a drawing -/
namespace WeakUnits.Rewriting
open Orders Line
variable {P : Rules} {A : Signature P.Edge} {D : Board P} {F : Fill A P.sig}
  {c : D.Event → Option A.Box}

/-- The chosen path is the internal history, without whiskers. -/
structure Occurrence (D : Board P) (p : Path P) (S : D.Event → Prop) where
  block : Block D.tile
  occurs : block.occurs D.order
  body : block.body = p.steps
  src : read block.lower = p.src
  dst : read block.upper = p.dst
  support : ∀ e, e ∈ block.code ↔ S e

namespace Occurrence
variable {p : Path P} {S T : D.Event → Prop}

theorem same (a : Occurrence D p S) (b : Occurrence D p T) (h : ∀ e, S e ↔ T e) :
    a.block = b.block := by
  have t := fun e => (a.support e).trans ((h e).trans (b.support e).symm)
  obtain ⟨l,x,y,_,k⟩ := Block.determined D.nodup a.occurs b.occurs t
  have r := a.body.trans b.body.symm
  have s := k r
  have eq {u v : Block D.tile} (l : u.left = v.left) (x : u.lower = v.lower)
      (y : u.upper = v.upper) (s : u.code = v.code) (r : u.body = v.body) : u = v := by
    cases u; cases v; cases l; cases x; cases y; cases s; cases r; rfl
  exact eq l x y s r

theorem nonempty (a : Occurrence D p S) : ∃ e, S e := by
  obtain ⟨e,m⟩ := List.exists_mem_of_ne_nil _ a.block.used
  exact ⟨e,(a.support e).mp m⟩

end Occurrence

abbrev Panel (D : Board P) (F : Fill A P.sig) (c : D.Event → Option A.Box) :=
  ∀ i, Occurrence D (F.insert i) (fun e => c e = some i)

theorem Trace.occurrence {p : List D.Event} {l : History (slots P A).rules}
    (h : Trace D F c D.input p l D.output) (full : F.Complete) (ok : Linear l)
    (r : Route (overlap D.tile) D.order p) (i : A.Box) :
    Nonempty (Occurrence D (F.insert i) (fun e => c e = some i)) := by
  obtain ⟨⟨u,b,v⟩,m,rfl⟩ := holes_mem.mp (ok.2 i)
  obtain ⟨l,k,rfl⟩ := List.mem_iff_append.mp m
  obtain ⟨a,b,w,x,y,rfl,t,supp⟩ := h.slot_support full ok.1 r
  have g : Plot D.tile x w (frame (P := P) u v (F.insert i).steps) y := t.single.1
  have f : Full (F.insert i).src (F.insert i).steps := by rw [F.src]; exact full i
  obtain ⟨B,e,d,j,k,_⟩ := Block.extract g (F.insert i).runs f
  exact ⟨⟨B,⟨a,b,by rw [e]; exact r⟩,d,j,k,by rw [e]; exact supp⟩⟩

theorem Context.Placed.panel {s : Context P A} (h : s.Placed F D c) (full : F.Complete) :
    Nonempty (Panel D F c) := by
  obtain ⟨p,g,rfl⟩ := s.rep
  obtain ⟨_,_,r,t⟩ := placed_iff.mp h
  exact ⟨fun i => Classical.choice (t.occurrence full g r i)⟩

namespace Board

abbrev Spare (c : D.Event → Option A.Box) := {e : D.Event // c e = none}
abbrev Index (c : D.Event → Option A.Box) := A.Box ⊕ Spare (A := A) (D := D) c

end Board

namespace Panel

variable (H : Panel D F c)

def part : Board.Index (A := A) (D := D) c → Block D.tile
  | .inl i => (H i).block
  | .inr e => Block.atom D.tile e.val

def owner (c : D.Event → Option A.Box) (e : D.Event) : Board.Index (A := A) (D := D) c :=
  match h : c e with
  | some i => .inl i
  | none => .inr ⟨e,h⟩

theorem owns (e : D.Event) (b : Board.Index (A := A) (D := D) c) :
    owner (D := D) (A := A) c e = b ↔ e ∈ (part H b).code := by
  cases b with
  | inl i =>
    change _ ↔ e ∈ (H i).block.code
    rw [(H i).support]
    unfold owner
    split <;> simp_all
  | inr x =>
    change _ ↔ e ∈ [x.val]
    rw [List.mem_singleton]
    unfold owner
    split
    · rename_i i h
      exact ⟨fun z => by contradiction, fun z =>
        False.elim (by rw [z,x.property] at h; contradiction)⟩
    · exact ⟨fun h => congrArg Subtype.val (Sum.inr.inj h),fun h => congrArg Sum.inr (Subtype.ext h)⟩

def partition : Partition D.tile D.order (Board.Index (A := A) (D := D) c) where
  nodup := D.nodup
  finite := D.finite
  part := part H
  owner := owner (D := D) (A := A) c
  owns := owns H
  occurs := by
    rintro (i|e)
    · exact (H i).occurs
    · exact atom_occurs _ (D.finite e.val)

def name : Board.Index (A := A) (D := D) c → (slots P A).Box
  | .inl i => .inl i
  | .inr e => .inr (D.tile e.val).rule

def project : Rename (Macro.rules (part H)).sig (slots P A) where
  box := name (D := D) (A := A) (c := c)
  src := by
    rintro (i|e)
    · exact ((H i).src.trans (F.src i)).symm
    · exact (D.tile e.val).src.symm
  dst := by
    rintro (i|e)
    · exact ((H i).dst.trans (F.dst i)).symm
    · exact (D.tile e.val).dst.symm

end Panel
end WeakUnits.Rewriting
