-- Ex. 3.9, §7.1, §7.3: typed languages of operations
import GradeSound.Algebra.Kleene

structure Typing (O : Type) (𝔼 : Type) where
  Ok  : 𝔼 → List O → 𝔼 → Prop
  nil {κ : 𝔼} : Ok κ [] κ
  app {κ₁ κ₂ κ₃ : 𝔼} {u v : List O} : Ok κ₁ u κ₂ → Ok κ₂ v κ₃ → Ok κ₁ (u ++ v) κ₃

structure TLang (T : Typing O 𝔼) (κ₁ κ₂ : 𝔼) where
  mem : List O → Prop
  ok  {w : List O} : mem w → T.Ok κ₁ w κ₂

theorem TLang.ext {T : Typing O 𝔼} {L M : TLang T κ₁ κ₂} (h : ∀ w, L.mem w ↔ M.mem w) : L = M := by
  cases L; cases M; cases funext fun w => propext (h w); rfl

inductive Star (L : List O → Prop) : List O → Prop where
  | nil : Star L []
  | app : L u → Star L v → Star L (u ++ v)

@[reducible] def Typing.lang (T : Typing O 𝔼) : TKA 𝔼 where
  Gr    := TLang T
  le L M := ∀ w, L.mem w → M.mem w
  seq L M := ⟨fun w => ∃ u v, L.mem u ∧ M.mem v ∧ u ++ v = w, fun ⟨_, _, hu, hv, h⟩ => h ▸ T.app (L.ok hu) (M.ok hv)⟩
  one _ := ⟨fun w => w = [], fun h => h ▸ T.nil⟩
  zero := ⟨fun _ => False, False.elim⟩
  union L M := ⟨fun w => L.mem w ∨ M.mem w, fun h => h.elim L.ok M.ok⟩
  star L := ⟨Star L.mem, fun h => by induction h with
    | nil => exact T.nil
    | app hu _ ih => exact T.app (L.ok hu) ih⟩
  le_refl _ h := h
  le_trans h₁ h₂ w h := h₂ w (h₁ w h)
  le_anti h₁ h₂ := TLang.ext fun w => ⟨h₁ w, h₂ w⟩
  assoc := TLang.ext fun w =>
    ⟨fun ⟨_, c, ⟨a, b, ha, hb, hab⟩, hc, h⟩ => ⟨a, b ++ c, ha, ⟨b, c, hb, hc, rfl⟩, by simp [← h, ← hab]⟩,
     fun ⟨a, _, ha, ⟨b, c, hb, hc, hbc⟩, h⟩ => ⟨a ++ b, c, ⟨a, b, ha, hb, rfl⟩, hc, by simp [← h, ← hbc]⟩⟩
  unitL := TLang.ext fun w =>
    ⟨fun ⟨_, _, hu, hv, h⟩ => by subst hu; simpa [← h] using hv, fun h => ⟨[], w, rfl, h, rfl⟩⟩
  unitR := TLang.ext fun w =>
    ⟨fun ⟨_, _, hu, hv, h⟩ => by subst hv; simpa [← h] using hu, fun h => ⟨w, [], h, rfl, by simp⟩⟩
  monoL h _ := fun ⟨u, v, hu, hv, e⟩ => ⟨u, v, hu, h v hv, e⟩
  monoR h _ := fun ⟨u, v, hu, hv, e⟩ => ⟨u, v, h u hu, hv, e⟩
  zero_le _ h := h.elim
  seq_zero := TLang.ext fun _ => ⟨fun ⟨_, _, _, h, _⟩ => h, False.elim⟩
  zero_seq := TLang.ext fun _ => ⟨fun ⟨_, _, h, _, _⟩ => h, False.elim⟩
  le_union_left _ h := .inl h
  le_union_right _ h := .inr h
  union_le h₁ h₂ w h := h.elim (h₁ w) (h₂ w)
  seq_union _ := fun ⟨u, v, hu, hv, e⟩ => hv.elim (fun h => .inl ⟨u, v, hu, h, e⟩) (fun h => .inr ⟨u, v, hu, h, e⟩)
  union_seq _ := fun ⟨u, v, hu, hv, e⟩ => hu.elim (fun h => .inl ⟨u, v, h, hv, e⟩) (fun h => .inr ⟨u, v, h, hv, e⟩)
  one_le_star _ h := h ▸ .nil
  seq_star_le _ := fun ⟨_, _, hu, hv, e⟩ => e ▸ .app hu hv
  star_ind h := by
    rintro _ ⟨u, v, hu, hv, rfl⟩
    induction hu with
    | nil => exact hv
    | app h₁ _ ih => rw [List.append_assoc]; exact h _ ⟨_, _, h₁, ih, rfl⟩
  star_ind_r h := by
    rintro _ ⟨u, v, hu, hv, rfl⟩
    induction hv generalizing u with
    | nil => simpa using hu
    | app h₁ _ ih => rw [← List.append_assoc]; exact ih _ (h _ ⟨_, _, hu, h₁, rfl⟩)

---------------------------------------- Typings ----------------------------------------

def Word.append {S : Ops O 𝔼} : Word S κ₁ κ₂ → Word S κ₂ κ₃ → Word S κ₁ κ₃
  | .nil, w => w
  | .cons o v, w => .cons o (v.append w)

theorem Word.toList_append {S : Ops O 𝔼} (v : Word S κ₁ κ₂) (w : Word S κ₂ κ₃) :
    (v.append w).toList = v.toList ++ w.toList := by
  induction v with
  | nil => rfl
  | cons o v ih => exact congrArg (o :: ·) (ih w)

def Ops.Runs (S : Ops O 𝔼) (κ₁ : 𝔼) (w : List O) (κ₂ : 𝔼) : Prop := ∃ v : Word S κ₁ κ₂, v.toList = w

def Typing.ofOps (S : Ops O 𝔼) : Typing O 𝔼 where
  Ok  := S.Runs
  nil := ⟨.nil, rfl⟩
  app := fun ⟨v, hv⟩ ⟨w, hw⟩ => ⟨v.append w, by rw [Word.toList_append, hv, hw]⟩

def Typing.cost (cost : O → Nat) : Typing O Nat where
  Ok n w m := (w.map cost).sum + m ≤ n
  nil := by simp
  app := fun h₁ h₂ => by simp [List.sum_append]; omega

def TLang.single {T : Typing O 𝔼} (o : O) (h : T.Ok κ₁ [o] κ₂) : TLang T κ₁ κ₂ :=
  ⟨fun w => w = [o], fun e => e ▸ h⟩

def TLang.letter (S : Ops O 𝔼) (o : O) : TLang (.ofOps S) (S.dom o) (S.cod o) :=
  .single o ⟨.cons o .nil, rfl⟩
