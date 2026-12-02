-- §4: a recipe for grade soundness (Defs. 4.1, 4.2, 4.4; Cor. 4.3; Lemma 4.5; Thm. 4.6)
import GradeSound.TraceBound

open TPoMonoid

variable {𝔼 : Type} [TPoMonoid 𝔼] {S : Sig O 𝔼} {P : GrType 𝔼} {Q : Type} {κ₁ κ₂ : 𝔼}

class Run (M : Type) (T : outParam Type) where
  run : Nat → M → T

notation:max "I^" n:max M:max => Run.run n M

structure GradeStep (S : Sig O 𝔼) (P : GrType 𝔼) where
  Value   {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : P e → Prop
  mayStop {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} (V : P e) : Value V → MayStop e
  step    {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : P e → Option (FreeE S P e)

structure Step (O : Type) (Q : Type) where
  Value : Q → Prop
  step  : Q → Option (Free O Q)

namespace GradeStep

local notation:50 "gr " w:max " ∙ " e':max " ≤ " e:51 => Sig.GrSeqLe S w e' e
local notation:50 "gr " w:max " ≤ " e:51 => Sig.GrLe S w e

def step' (G : GradeStep S P) {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} (M : P e) : FreeE S P e :=
  (G.step M).getD (.leaf M)

def run (G : GradeStep S P) {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : Nat → P e → FreeE S P e
  | 0, M => .leaf M
  | n + 1, M => (G.run n M).bind₁ G.step'

variable (G : GradeStep S P)

theorem run_bound {e : κ₁ ⇝ κ₂} (M : P e) (h : (w, L) ∈ Tr ⌊G.run n M⌋) :
    (gr w ∙ L.e ≤ e) ∧ (G.Value L.L → gr w ≤ e) :=
  let ⟨h₁, h₂⟩ := tree_bound _ h
  ⟨h₁, fun hL => h₂ (G.mayStop L.L hL)⟩

end GradeStep

namespace Step

def step' (U : Step O Q) (M : Q) : Free O Q := (U.step M).getD (.leaf M)

def run (U : Step O Q) : Nat → Q → Free O Q
  | 0, M => .leaf M
  | n + 1, M => U.run n M >>= U.step'

end Step

structure Erasure (G : GradeStep S P) (U : Step O Q) where
  erase      {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : P e → Q
  step_erase {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} (M : P e) : (·.erase erase) <$> G.step M = U.step (erase M)
  value_erase {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} (M : P e) : U.Value (erase M) → G.Value M

namespace Erasure

local notation:50 "gr " w:max " ∙ " e':max " ≤ " e:51 => Sig.GrSeqLe S w e' e
local notation:50 "gr " w:max " ≤ " e:51 => Sig.GrLe S w e

variable {G : GradeStep S P} {U : Step O Q} (E : Erasure G U)

theorem step'_erase {e : κ₁ ⇝ κ₂} (M : P e) : (G.step' M).erase E.erase = U.step' (E.erase M) := by
  unfold GradeStep.step' Step.step'
  rw [← E.step_erase M]
  cases G.step M <;> rfl

theorem erase_run {e : κ₁ ⇝ κ₂} (M : P e) : ∀ n, (G.run n M).erase E.erase = U.run n (E.erase M)
  | 0 => rfl
  | n + 1 => by
    rw [GradeStep.run, FreeE.erase_bind₁ E.step'_erase, erase_run M n]; rfl

theorem grade_soundness {e : κ₁ ⇝ κ₂} (M : P e) (h : (w, L) ∈ Tr (U.run n (E.erase M))) :
    (∃ L', (w, L') ∈ Tr ⌊G.run n M⌋ ∧ E.erase L'.L = L ∧ gr w ∙ L'.e ≤ e) ∧ (U.Value L → gr w ≤ e) := by
  rw [← E.erase_run] at h
  obtain ⟨⟨e', L'⟩, hL', rfl, v, hw, hv⟩ := trace_bound _ h
  refine ⟨⟨_, hL', rfl, v, hw, hv⟩, fun hV => ?_⟩
  dsimp only at v hw hv hV ⊢
  cases G.mayStop L' (E.value_erase L' hV) with
  | intro h1 => exact ⟨v, hw, le_of_seq_le h1 hv⟩

end Erasure
