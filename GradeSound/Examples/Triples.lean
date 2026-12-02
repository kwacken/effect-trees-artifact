-- §7.2: Hoare triples as grades, for any commands acting on a state (Cor. 7.2)
import GradeSound.Model.Hoare
import GradeSound.Lang.GPCFErase

open GPCF MPCF TPoMonoid TKA

namespace Triples

structure Commands (S : Type) where
  C       : Type
  rel     : C → S → S → Prop
  run     : C → Nat → StateM S Nat
  run_rel : ∀ c n s, rel c s (run c n s).2

variable {S : Type} {K : Commands S}

inductive Op (K : Commands S) where
  | cmd (c : K.C) (P Q : S → Prop) (h : ∀ {s s'}, P s → K.rel c s s' → Q s')
  | skip (P Q : S → Prop) (h : ∀ s, P s → Q s)

def Op.pre : Op K → S → Prop
  | .cmd _ P _ _ => P | .skip P _ _ => P

def Op.post : Op K → S → Prop
  | .cmd _ _ Q _ => Q | .skip _ Q _ => Q

def Op.rel : Op K → S → S → Prop
  | .cmd c .. => K.rel c | .skip .. => Eq

def Op.triple : (o : Op K) → Triple o.pre o.post
  | .cmd c _ _ h => ⟨K.rel c, h⟩
  | .skip _ _ h  => ⟨Eq, fun hP e => e ▸ h _ hP⟩

scoped instance : TKA (S → Prop) := Hoare S

abbrev Copies (K : Commands S) : Sig (Op K) (S → Prop) := ⟨⟨Op.pre, Op.post⟩, Op.triple⟩

---------------------------------------- Running ----------------------------------------

def run : Op K → Nat → StateM S Nat
  | .cmd c .., n => K.run c n
  | .skip .., _  => fun s => (0, s)

def Relates : List (Op K) → S → S → Prop
  | [], s, s' => s = s'
  | o :: w, s, s'' => ∃ s', o.rel s s' ∧ Relates w s' s''

theorem run_trace (t : Free (Op K) A) (h : t.init run s = (L, s')) : ∃ w, (w, L) ∈ Tr t ∧ Relates w s s' := by
  induction t generalizing s with
  | leaf a => cases h; exact ⟨[], .leafTr, rfl⟩
  | node o n c ih =>
    obtain ⟨w, hw, hr⟩ := ih (run o n s).1 h
    refine ⟨o :: w, .nodeTr hw, _, ?_, hr⟩
    cases o <;> first | exact K.run_rel _ n s | rfl

theorem word_relates : (v : Word (Copies K).toOps κ₁ κ₂) → Relates v.toList s s' → v.gr.rel s s'
  | .nil, h => h
  | .cons o v, h => by
    obtain ⟨_, h₁, h₂⟩ := h
    exact ⟨_, by cases o <;> exact h₁, word_relates v h₂⟩

variable {τ : GPCF.Ty (S → Prop)} {Pre Post : S → Prop} {e : Pre ⇝ Post} {L : Op K ⨟ • ⊢ .mon ⌊τ⌋}

theorem partial_correctness (M : Copies K ⨟ • ⊢ .mon e τ) (hs : Pre s)
    (h : (I^n ⌊M⌋).init run s = (L, s')) (hL : L.Value) : Post s' := by
  obtain ⟨w, hw, hr⟩ := run_trace _ h
  obtain ⟨v, rfl, hle⟩ := (grade_soundness M hw).2 hL
  exact e.ok hs (hle _ _ (word_relates v hr))

theorem in_flight (M : Copies K ⨟ • ⊢ .mon e τ) (hs : Pre s) (h : (I^n ⌊M⌋).init run s = (L, s')) :
    ∃ L' ∈ I^n M, ⌊L'.L⌋ = L ∧ L'.input s' := by
  obtain ⟨w, hw, hr⟩ := run_trace _ h
  obtain ⟨L', hL', hE, ⟨v, rfl, -⟩, -⟩ := (grade_soundness M hw).1
  exact ⟨L', ⟨_, hL'⟩, hE, v.gr.ok hs (word_relates v hr)⟩

end Triples
