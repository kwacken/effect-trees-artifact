-- §7.2: relations with Hoare triples
import GradeSound.Algebra.Kleene

structure Triple (P Q : St → Prop) where
  rel : St → St → Prop
  ok  {s s' : St} : P s → rel s s' → Q s'

theorem Triple.ext {P Q : St → Prop} {c d : Triple P Q} (h : ∀ s s', c.rel s s' ↔ d.rel s s') : c = d := by
  cases c; cases d; cases funext fun s => funext fun s' => propext (h s s'); rfl

inductive RTC (r : St → St → Prop) : St → St → Prop where
  | refl : RTC r s s
  | step : r s t → RTC r t u → RTC r s u

@[reducible] def Hoare (St : Type) : TKA (St → Prop) where
  Gr    := Triple
  le c d := ∀ s s', c.rel s s' → d.rel s s'
  seq c d := ⟨fun s s'' => ∃ s', c.rel s s' ∧ d.rel s' s'', fun hP ⟨_, h₁, h₂⟩ => d.ok (c.ok hP h₁) h₂⟩
  one _ := ⟨Eq, fun hP h => h ▸ hP⟩
  zero := ⟨fun _ _ => False, fun _ h => h.elim⟩
  union c d := ⟨fun s s' => c.rel s s' ∨ d.rel s s', fun hP h => h.elim (c.ok hP) (d.ok hP)⟩
  star c := ⟨RTC c.rel, fun hP h => by induction h with
    | refl => exact hP
    | step h₁ _ ih => exact ih (c.ok hP h₁)⟩
  le_refl _ _ h := h
  le_trans h₁ h₂ s s' h := h₂ s s' (h₁ s s' h)
  le_anti h₁ h₂ := Triple.ext fun s s' => ⟨h₁ s s', h₂ s s'⟩
  assoc := Triple.ext fun _ _ =>
    ⟨fun ⟨_, ⟨_, h₁, h₂⟩, h₃⟩ => ⟨_, h₁, _, h₂, h₃⟩, fun ⟨_, h₁, _, h₂, h₃⟩ => ⟨_, ⟨_, h₁, h₂⟩, h₃⟩⟩
  unitL := Triple.ext fun _ _ => ⟨fun ⟨_, h₁, h₂⟩ => h₁ ▸ h₂, fun h => ⟨_, rfl, h⟩⟩
  unitR := Triple.ext fun _ _ => ⟨fun ⟨_, h₁, h₂⟩ => h₂ ▸ h₁, fun h => ⟨_, h, rfl⟩⟩
  monoL h _ _ := fun ⟨t, h₁, h₂⟩ => ⟨t, h₁, h _ _ h₂⟩
  monoR h _ _ := fun ⟨t, h₁, h₂⟩ => ⟨t, h _ _ h₁, h₂⟩
  zero_le _ _ h := h.elim
  seq_zero := Triple.ext fun _ _ => ⟨fun ⟨_, _, h⟩ => h, False.elim⟩
  zero_seq := Triple.ext fun _ _ => ⟨fun ⟨_, h, _⟩ => h, False.elim⟩
  le_union_left _ _ h := .inl h
  le_union_right _ _ h := .inr h
  union_le h₁ h₂ s s' h := h.elim (h₁ s s') (h₂ s s')
  seq_union _ _ := fun ⟨t, h₁, h₂⟩ => h₂.elim (fun h => .inl ⟨t, h₁, h⟩) (fun h => .inr ⟨t, h₁, h⟩)
  union_seq _ _ := fun ⟨t, h₁, h₂⟩ => h₁.elim (fun h => .inl ⟨t, h, h₂⟩) (fun h => .inr ⟨t, h, h₂⟩)
  one_le_star _ _ h := h ▸ .refl
  seq_star_le _ _ := fun ⟨_, h₁, h₂⟩ => .step h₁ h₂
  star_ind h := by
    rintro _ _ ⟨_, h₁, h₂⟩
    induction h₁ with
    | refl => exact h₂
    | step h₃ _ ih => exact h _ _ ⟨_, h₃, ih h₂⟩
  star_ind_r h := by
    rintro s _ ⟨t, h₁, h₂⟩
    induction h₂ generalizing s with
    | refl => exact h₁
    | step h₃ _ ih => exact ih _ (h _ _ ⟨_, h₁, h₃⟩)
