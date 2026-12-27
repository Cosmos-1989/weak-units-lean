module
public import WeakUnits.DiagonalCoend

@[expose] public section

/-! # The comparison between the horizontal row and the diagonal by adjunction -/

namespace WeakUnits.Rezk.Kan
open Tamsamani Transfer
noncomputable section
open Classical
universe u v
variable {m n k l r : Nat}

namespace Embedding
variable {K L : Space.{u} 0} {A B : Space.{v} 1}

def sheet (K : Space.{u} 0) : Space.{u} 1 where
  pt p _ := K.pt () p.1
  res a _ x := K.res () a.1 x
  ident x := K.ident x
  comp a b _ _ x := K.comp () () a.1 b.1 x

def front (A : Space.{v} 1) : Space.{v} 0 where
  pt _ m := A.pt (m,()) 0
  res _ a x := A.res (horizontalOp a) (Delta.ident 0) x
  ident x := A.ident x
  comp _ _ a b x := A.comp (horizontalOp a) (horizontalOp b) _ _ x

def includeRow (A : Space.{v} 1) : Hom (front A) (diagonal A) where
  app {_ k} x := A.res (horizontalOp (Delta.ident k)) (Delta.drop k) x
  nat _ d x := (A.comp _ (horizontalOp d) _ (Delta.ident 0) x).trans
    (A.comp (horizontalOp d) (horizontalOp (Delta.ident _)) d (Delta.drop _) x).symm

def flatten (f : Hom K (front A)) : Hom (sheet K) A where
  app {p k} x := A.res (Op.ident p) (Delta.drop k) (f.app x)
  nat {p q k l} a b x := by
    refine (congrArg (A.res (Op.ident p) (Delta.drop k)) (f.nat () a.1 x)).trans ?_
    exact (A.comp (Op.ident p) a (Delta.drop k) (Delta.ident 0) _).trans
      (A.comp a (Op.ident q) b (Delta.drop l) _).symm

def takeRow (f : Hom (sheet K) A) : Hom K (front A) :=
  ⟨fun {_ m} x => f.app (p := (m,())) (k := 0) x,
    fun _ a x => f.nat (horizontalOp a) (Delta.ident 0) x⟩

def project (K : Space.{u} 0) : Hom (spread K) (sheet K) where
  app {p k} := Quot.lift (fun y : Pairing K p.1 k => K.res () y.first y.simplex)
    (by rintro _ _ ⟨z,d,a,b⟩; exact K.comp () () a d z)
  nat a b x := Quot.inductionOn x fun y => (K.comp () () a.1 y.first y.simplex).symm

theorem taken (f : Hom K (front A)) : takeRow (flatten f) = f := by
  apply Hom.ext
  intro p k x
  exact (congrArg (fun d => A.res (horizontalOp (Delta.ident k)) d (f.app x))
    (Delta.to_zero (Delta.ident 0)).symm).trans (A.ident (f.app x))

theorem flattened (f : Hom (sheet K) A) : flatten (takeRow f) = f := by
  apply Hom.ext
  intro p k x
  exact (f.nat (Op.ident p) (Delta.drop k) x).symm.trans
    (congrArg (f.app (p := p) (k := k)) (K.ident x))

theorem sample_project (f : Hom (sheet K) A) :
    sample ((project K).comp f) = (takeRow f).comp (includeRow A) := by
  apply Hom.ext
  intro p k x
  exact f.nat (horizontalOp (Delta.ident k)) (Delta.drop k) x

end Embedding
end
end WeakUnits.Rezk.Kan
