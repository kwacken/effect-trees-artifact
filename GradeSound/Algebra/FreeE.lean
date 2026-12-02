-- §3.1–3.2, Defs. 3.3–3.5, Lemma 3.6: flexibly graded monads, the flexibly graded freer monad, erasure
import GradeSound.Algebra.Free

open TPoMonoid

variable {𝔼 : Type} [TPoMonoid 𝔼] {κ₁ κ₂ κ₃ : 𝔼}

abbrev GrType (𝔼 : Type) [Grades 𝔼] := ∀ ⦃κ₁ κ₂ : 𝔼⦄, (κ₁ ⇝ κ₂) → Type

class Graded (P : GrType 𝔼) where
  coerce {κ₁ κ₂ : 𝔼} {e₁ e₂ : κ₁ ⇝ κ₂} : e₁ ≤ e₂ → P e₁ → P e₂

class FlexMonad (T : GrType 𝔼 → GrType 𝔼) where
  pure {P : GrType 𝔼} {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : P e → T P e
  bind {P Q : GrType 𝔼} {κ₁ κ₂ κ₃ : 𝔼} {e₁ : κ₁ ⇝ κ₂} {e₂ : κ₂ ⇝ κ₃} :
    T P e₁ → (∀ {κ'} {e' : κ' ⇝ κ₂}, P e' → T Q (e' ∙ e₂)) → T Q (e₁ ∙ e₂)

inductive FreeE (S : Sig O 𝔼) (P : GrType 𝔼) : GrType 𝔼 where
  | leaf   {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : P e → FreeE S P e
  | node   {κ : 𝔼} (o : O) {e : S.cod o ⇝ κ} : Nat → (Nat → FreeE S P e) → FreeE S P (S.gr o ∙ e)
  | coerce {κ₁ κ₂ : 𝔼} {e₁ e₂ : κ₁ ⇝ κ₂} : e₁ ≤ e₂ → FreeE S P e₁ → FreeE S P e₂

@[pp_using_anonymous_constructor]
structure Leaf (P : GrType 𝔼) (κ₂ : 𝔼) where
  {κ₁ : 𝔼}
  e : κ₁ ⇝ κ₂
  L : P e

abbrev Leaf.input {P : GrType 𝔼} (L : Leaf P κ₂) : 𝔼 := L.κ₁

namespace FreeE

variable {S : Sig O 𝔼} {P Q : GrType 𝔼}

def cast {e₁ e₂ : κ₁ ⇝ κ₂} (h : e₁ = e₂) (t : FreeE S P e₁) : FreeE S P e₂ := h ▸ t

def bind {κ₁ κ₂ κ₃ : 𝔼} {e₁ : κ₁ ⇝ κ₂} {e₂ : κ₂ ⇝ κ₃} :
    FreeE S P e₁ → (∀ {κ'} {e' : κ' ⇝ κ₂}, P e' → FreeE S Q (e' ∙ e₂)) → FreeE S Q (e₁ ∙ e₂)
  | leaf p, k => k p
  | node o n c, k => (node o n fun m => (c m).bind k).cast assoc.symm
  | coerce h t, k => coerce (monoR h) (t.bind k)

def bind₁ {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} :
    FreeE S P e → (∀ {κ₁ κ₂} {e' : κ₁ ⇝ κ₂}, P e' → FreeE S Q e') → FreeE S Q e
  | leaf p, k => k p
  | node o n c, k => node o n fun m => (c m).bind₁ k
  | coerce h t, k => coerce h (t.bind₁ k)

infixl:55 " >>= " => FreeE.bind

instance : Graded (FreeE S P) where
  coerce := coerce

instance : FlexMonad (FreeE S) where
  pure := leaf
  bind := bind

def erase {κ₂ : 𝔼} (f : ∀ {κ} {e' : κ ⇝ κ₂}, P e' → A) {κ₁ : 𝔼} {e : κ₁ ⇝ κ₂} : FreeE S P e → Free O A
  | leaf p => .leaf (f p)
  | node o n k => .node o n fun m => (k m).erase f
  | coerce _ t => t.erase f

def eraseLeaf {e : κ₁ ⇝ κ₂} (t : FreeE S P e) : Free O (Leaf P κ₂) := t.erase (Leaf.mk _)

notation "⌊" t "⌋" => FreeE.eraseLeaf t

instance {e : κ₁ ⇝ κ₂} : Membership (Leaf P κ₂) (FreeE S P e) := ⟨fun t L => ∃ w, Tr ⌊t⌋ w L⟩

theorem erase_cast {f : ∀ {κ} {e : κ ⇝ κ₂}, P e → A} {e₁ e₂ : κ₁ ⇝ κ₂} (h : e₁ = e₂)
    (t : FreeE S P e₁) : (t.cast h).erase f = t.erase f := by
  cases h; rfl

theorem erase_bind {f : ∀ {κ} {e : κ ⇝ κ₂}, P e → A} {g : ∀ {κ} {e : κ ⇝ κ₃}, Q e → B}
    {e₁ : κ₁ ⇝ κ₂} {e₂ : κ₂ ⇝ κ₃} {k : ∀ {κ'} {e' : κ' ⇝ κ₂}, P e' → FreeE S Q (e' ∙ e₂)}
    {k' : A → Free O B} (h : ∀ {κ'} {e' : κ' ⇝ κ₂} (p : P e'), (k p).erase g = k' (f p))
    (t : FreeE S P e₁) : (t.bind k).erase g = (t.erase f).bind k' := by
  induction t with
  | leaf p => exact h p
  | node o n c ih =>
    simp only [bind, erase_cast, erase, Free.bind]
    exact congrArg _ (funext fun m => ih m h)
  | coerce _ t ih => exact ih h

theorem erase_bind₁ {f : ∀ {κ} {e : κ ⇝ κ₂}, P e → A} {g : ∀ {κ} {e : κ ⇝ κ₂}, Q e → B}
    {e : κ₁ ⇝ κ₂} {k : ∀ {κ₁ κ₂} {e' : κ₁ ⇝ κ₂}, P e' → FreeE S Q e'} {k' : A → Free O B}
    (h : ∀ {κ} {e' : κ ⇝ κ₂} (p : P e'), (k p).erase g = k' (f p))
    (t : FreeE S P e) : (t.bind₁ k).erase g = (t.erase f).bind k' := by
  induction t with
  | leaf p => exact h p
  | node o n c ih => exact congrArg (Free.node o n) (funext fun m => ih m h)
  | coerce _ t ih => exact ih h

end FreeE
