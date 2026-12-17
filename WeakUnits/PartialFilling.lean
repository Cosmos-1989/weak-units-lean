module
public import WeakUnits.Simultaneous

@[expose] public section

/-!
# Leaving some holes open

A partial injection, onto the smaller set of holes, specifies which
letters to keep. All other holes receive their assigned paths. The
substitution keeps every ordinary letter fixed.
-/
namespace WeakUnits.Rewriting
open Color

variable {P : Rules} {A B C : Signature P.Edge}

abbrev ordinary (P : Rules) (A : Signature P.Edge) : Rename P.sig (slots P A) :=
  ⟨Sum.inr,fun _ => rfl,fun _ => rfl⟩

structure Keep (P : Rules) (A B : Signature P.Edge) where
  key : A.Box → Option B.Box
  onto : ∀ b, ∃ i, key i = some b
  inj : ∀ {i j b}, key i = some b → key j = some b → i = j
  src : ∀ {i b}, key i = some b → B.input b = A.input i
  dst : ∀ {i b}, key i = some b → B.output b = A.output i

namespace Keep

variable (K : Keep P A B) (F : Fill A P.sig) (G : Fill B P.sig)

def Agrees : Prop := ∀ ⦃i b⦄, K.key i = some b → F.insert i = G.insert b

def piece (i : A.Box) : Path (slots P B).rules :=
  match K.key i with
  | some b => Path.box _ (.inl b)
  | none => (ordinary P B).path (F.insert i)

theorem hit {i b} (e : K.key i = some b) :
    K.piece F i = Path.box (slots P B).rules (.inl b) := by simp [piece,e]

theorem miss {i} (e : K.key i = none) :
    K.piece F i = (ordinary P B).path (F.insert i) := by simp [piece,e]

def pieces : Fill A (slots P B) where
  insert := K.piece F
  src i := by
    cases h : K.key i with
    | none => rw [K.miss F h]; exact F.src i
    | some j => rw [K.hit F h,Path.src_box]; exact K.src h
  dst i := by
    cases h : K.key i with
    | none => rw [K.miss F h]; exact F.dst i
    | some j => rw [K.hit F h,Path.dst_box]; exact K.dst h

def cut : Fill (slots P A) (slots P B) := (K.pieces F).join (ordinary P B).fill

theorem cut_hit {i b} (e : K.key i = some b) :
    (K.cut F).insert (.inl i) = Path.box (slots P B).rules (.inl b) := K.hit F e

theorem cut_miss {i} (e : K.key i = none) :
    (K.cut F).insert (.inl i) = (ordinary P B).path (F.insert i) := K.miss F e

theorem old (a : P.Box) :
    (K.cut F).insert (.inr a) = Path.box (slots P B).rules (.inr a) := rfl

theorem keeps_old :
    (ordinary P A).fill.comp (K.cut F) = (ordinary P B).fill := by
  exact Fill.ext fun a => ((K.cut F).path_box (.inr a)).trans (K.old F a)

theorem old_path (p : Path P) :
    (K.cut F).path ((ordinary P A).path p) = (ordinary P B).path p := by
  rw [← Rename.fill_path,← Fill.path_comp,K.keeps_old,Rename.fill_path]

theorem old_mark (G : Fill B P.sig) :
    (ordinary P B).fill.comp G.mark = (paint P none).fill := by
  exact Fill.ext fun a => G.mark.path_box (.inr a)

theorem old_mark_path (G : Fill B P.sig) (p : Path P) :
    G.mark.path ((ordinary P B).path p) = (paint P none).path p := by
  rw [← Rename.fill_path,← Fill.path_comp,old_mark,Rename.fill_path]

theorem old_plug (G : Fill B P.sig) :
    (ordinary P B).fill.comp G.plug = Fill.unit P.sig := by
  exact Fill.ext fun a => G.plug.path_box (.inr a)

theorem closes (h : K.Agrees F G) : (K.cut F).comp G.plug = F.plug := by
  apply Fill.ext
  rintro (i|a)
  · change G.plug.path ((K.cut F).insert (.inl i)) = F.insert i
    cases e : K.key i with
    | none =>
      rw [K.cut_miss F e,← Rename.fill_path,← Fill.path_comp,old_plug,Fill.path_unit]
    | some b =>
      rw [K.cut_hit F e,Fill.path_box,h e]
      rfl
  · exact G.plug.path_box (.inr a)

def tag (v : Option A.Box) : Option B.Box := v.bind K.key

theorem marked (h : K.Agrees F G) : (K.cut F).comp G.mark =
    F.mark.comp (Color.map P K.tag).fill := by
  apply Fill.ext
  rintro (i|a)
  · change G.mark.path ((K.cut F).insert (.inl i)) =
      (Color.map P K.tag).fill.path ((paint P (some i)).path (F.insert i))
    rw [Rename.fill_path,Color.change]
    change _ = (paint P (K.key i)).path (F.insert i)
    cases e : K.key i with
    | none => rw [K.cut_miss F e,old_mark_path]
    | some b =>
      rw [K.cut_hit F e,Fill.path_box,h e]
      rfl
  · change G.mark.path (Path.box _ (.inr a)) =
      (Color.map P K.tag).fill.path (Path.box _ (a,none))
    rw [Fill.path_box,Fill.path_box]
    rfl

theorem same_cut {F F' : Fill A P.sig}
    (h : ∀ i, K.key i = none → F.insert i = F'.insert i) : K.cut F = K.cut F' := by
  apply Fill.ext
  rintro (i|a)
  · cases e : K.key i with
    | none => rw [K.cut_miss F e,K.cut_miss F' e,h i e]
    | some b => rw [K.cut_hit F e,K.cut_hit F' e]
  · rfl

end Keep
end WeakUnits.Rewriting
