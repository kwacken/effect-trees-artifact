-- §3.2, Thm. 3.7 and Cor. 3.8: the trace bound
import GradeSound.Algebra.FreeE

open TPoMonoid

variable {𝔼 : Type} [TPoMonoid 𝔼] {O : Type} {S : Sig O 𝔼} {P : GrType 𝔼} {κ₁ κ₂ : 𝔼}

local notation:50 "gr " w:max " ∙ " e':max " ≤ " e:51 => Sig.GrSeqLe S w e' e
local notation:50 "gr " w:max " ≤ " e:51 => Sig.GrLe S w e

theorem trace_bound {f : ∀ {κ} {e' : κ ⇝ κ₂}, P e' → A} {e : κ₁ ⇝ κ₂} (t : FreeE S P e)
    (h : (w, a) ∈ Tr (t.erase f)) : ∃ L, (w, L) ∈ Tr ⌊t⌋ ∧ a = f L.L ∧ gr w ∙ L.e ≤ e := by
  induction t generalizing w with
  | leaf p =>
    cases h
    exact ⟨⟨_, p⟩, .leafTr, rfl, .nil, rfl, by rw [Word.gr, unitL]; exact le_refl⟩
  | node o n k ih =>
    cases h with
    | nodeTr h =>
      obtain ⟨L, hL, rfl, v, rfl, hv⟩ := ih _ h
      exact ⟨L, .nodeTr hL, rfl, .cons o v, rfl, by rw [Word.gr, assoc]; exact monoL hv⟩
  | coerce hle t ih =>
    obtain ⟨L, hL, rfl, v, rfl, hv⟩ := ih h
    exact ⟨L, hL, rfl, v, rfl, le_trans hv hle⟩

theorem tree_bound {e : κ₁ ⇝ κ₂} (t : FreeE S P e) (h : (w, L) ∈ Tr ⌊t⌋) :
    (gr w ∙ L.e ≤ e) ∧ (MayStop L.e → gr w ≤ e) := by
  obtain ⟨⟨e', p⟩, -, hL, v, hw, hv⟩ := trace_bound t h
  subst hL
  refine ⟨⟨v, hw, hv⟩, fun hs => ?_⟩
  dsimp only at hs ⊢
  cases hs with
  | intro h1 => exact ⟨v, hw, le_of_seq_le h1 hv⟩
