module
public import WeakUnits.ExpandedLines

@[expose] public section

/-! # Incoming and outgoing sublists of a path across one padded letter -/

namespace WeakUnits.Cells.Plane.Paths.Arms
open Native Band Panel Ribbon PathCode Ribbon.Adjoin Wiring.Address
open Theta.Positive.PureSite Native.FreeSource Native.Diagram
variable {O : Type} {E : (objects O).Ends → Type} {G : (paths E).Ends → Type}
    {x y z : Tile G} {α β γ δ : Sigma G} {i j k M : Nat}
    {p q : Alphabet.Word (two G)}
noncomputable section

namespace Padding
variable {R : Amount G} {u v w : Tile (Adjoin G)} {e : Sigma E}
    {a b c : Sigma (Adjoin G)} {d f : Bool} {h m n : Nat} {q : Piece (paths E)}

variable {l l' r r' : List (Sigma G)} {a₁ a₂ b₁ b₂ t t' : List (Sigma (Adjoin G))}

theorem inserted (p : Sheet (ink β d) i q j m u) (h : Path (widths E) u t) :
    Inserts G m t := by
  obtain ⟨_,_,g⟩ := h
  exact ⟨fun a s => Nat.ne_of_gt (present g s) (sheet_empty a p),fun k => (Nat.ne_of_gt p.pos k).elim⟩

theorem in_path (p : Front (ink α false) (Tile.symbol (old α.2)) m u)
    (h : Path (widths E) u t) :
    ∃ a, Inserts G m a ∧ t = a ++ [lifted α] := by
  cases p with
  | zero =>
    obtain ⟨_,_,_,_,rfl⟩ := h
    exact ⟨[],.zero,rfl⟩
  | add f g =>
    obtain ⟨a,b,c,⟨_,_,_,_,rfl⟩,rfl⟩ := Path.split g h
    exact ⟨_,inserted f c,rfl⟩

theorem at_letter (p : Made R α.2 u) (h : Path (widths E) u t) : Expands R [α] t := by
  obtain ⟨x,f,g⟩ := p
  change Front (ink α false) (Tile.symbol (old α.2)) (R.inlet α) x at f
  change Back (ink α true) x (R.outlet α) u at g
  generalize e : R.outlet α = n at g
  have k : ∃ a b, Inserts G (R.inlet α) a ∧ Inserts G n b ∧ t = a ++ lifted α :: b := by
    cases g with
    | zero =>
      obtain ⟨_,a,rfl⟩ := in_path f h
      exact ⟨_,[],a,.zero,rfl⟩
    | add q k =>
      obtain ⟨a,b,t₀,t₁,rfl⟩ := Path.split k h
      obtain ⟨p,j,rfl⟩ := in_path f t₀
      exact ⟨_,_,j,inserted q t₁,by rw [List.append_assoc]; rfl⟩
  obtain ⟨a,b,i,j,rfl⟩ := k
  rw [← e] at j
  have v := Expands.cons (R := R) (α := α) i j .nil
  rwa [List.append_nil] at v

theorem route_exists (R : Amount G) (g : Sigma G)
    (a : i < (widths E).len (Tile.symbol g.2).src)
    (b : j < (widths E).len (Tile.symbol g.2).tgt) :
    ∃ t, travel (widths E) ((pad R).act (Tile.symbol g.2)) i j t ∧ Expands R [g] t := by
  have c := Wrap.code (made R g.2) (Constant.single (widths E) _)
  obtain ⟨t,h,_⟩ := (c i j _).mpr ⟨a,b,rfl⟩
  exact ⟨t,h,at_letter (made R _) ⟨_,_,h⟩⟩

end Padding
end
end WeakUnits.Cells.Plane.Paths.Arms
