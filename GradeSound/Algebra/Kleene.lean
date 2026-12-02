-- §3.1, §5.1: typed Kleene algebra, for typing conditionals and fixpoints
import GradeSound.Algebra.Pomonoid

open TPoMonoid

class Kleene (𝔼 : Type) extends TPoMonoid 𝔼 where
  zero  {κ₁ κ₂ : 𝔼} : κ₁ ⇝ κ₂
  union {κ₁ κ₂ : 𝔼} : (κ₁ ⇝ κ₂) → (κ₁ ⇝ κ₂) → (κ₁ ⇝ κ₂)
  star  {κ : 𝔼} : (κ ⇝ κ) → (κ ⇝ κ)

instance [Kleene 𝔼] {κ₁ κ₂ : 𝔼} : OfNat (κ₁ ⇝ κ₂) 0 := ⟨Kleene.zero⟩
instance [Kleene 𝔼] {κ₁ κ₂ : 𝔼} : Add (κ₁ ⇝ κ₂) := ⟨Kleene.union⟩
postfix:max "⋆" => Kleene.star

class TKA (𝔼 : Type) extends Kleene 𝔼 where
  zero_le  {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : 0 ≤ e
  seq_zero {κ₁ κ₂ κ₃ : 𝔼} {e : κ₁ ⇝ κ₂} : e ∙ (0 : κ₂ ⇝ κ₃) = 0
  zero_seq {κ₁ κ₂ κ₃ : 𝔼} {e : κ₂ ⇝ κ₃} : (0 : κ₁ ⇝ κ₂) ∙ e = 0
  le_union_left  {κ₁ κ₂ : 𝔼} {e₁ e₂ : κ₁ ⇝ κ₂} : e₁ ≤ e₁ + e₂
  le_union_right {κ₁ κ₂ : 𝔼} {e₁ e₂ : κ₁ ⇝ κ₂} : e₂ ≤ e₁ + e₂
  union_le       {κ₁ κ₂ : 𝔼} {e₁ e₂ e : κ₁ ⇝ κ₂} : e₁ ≤ e → e₂ ≤ e → e₁ + e₂ ≤ e
  seq_union {κ₁ κ₂ κ₃ : 𝔼} {e : κ₁ ⇝ κ₂} {e₁ e₂ : κ₂ ⇝ κ₃} : e ∙ (e₁ + e₂) ≤ e ∙ e₁ + e ∙ e₂
  union_seq {κ₁ κ₂ κ₃ : 𝔼} {e₁ e₂ : κ₁ ⇝ κ₂} {e : κ₂ ⇝ κ₃} : (e₁ + e₂) ∙ e ≤ e₁ ∙ e + e₂ ∙ e
  one_le_star  {κ : 𝔼} {e : κ ⇝ κ} : 1 ≤ e⋆
  seq_star_le  {κ : 𝔼} {e : κ ⇝ κ} : e ∙ e⋆ ≤ e⋆
  star_ind     {κ κ' : 𝔼} {e : κ ⇝ κ} {x : κ ⇝ κ'} : e ∙ x ≤ x → e⋆ ∙ x ≤ x
  star_ind_r   {κ κ' : 𝔼} {e : κ ⇝ κ} {x : κ' ⇝ κ} : x ∙ e ≤ x → x ∙ e⋆ ≤ x

open TKA

variable {𝔼 : Type} [TKA 𝔼] {κ : 𝔼}

def Kleene.plus (e : κ ⇝ κ) : κ ⇝ κ := e ∙ e⋆

postfix:max "⁺" => Kleene.plus

theorem star_unfold {e : κ ⇝ κ} : 1 + e ∙ e⋆ ≤ e⋆ := union_le one_le_star seq_star_le
