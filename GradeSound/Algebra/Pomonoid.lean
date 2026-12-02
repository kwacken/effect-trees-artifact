-- §3.1–3.2, Def. 3.2: typed pomonoids; operations, their grades, and the words that compose

class Grades (𝔼 : Type) where
  Gr  : 𝔼 → 𝔼 → Type
  le  : Gr κ₁ κ₂ → Gr κ₁ κ₂ → Prop
  seq : Gr κ₁ κ₂ → Gr κ₂ κ₃ → Gr κ₁ κ₃
  one : (κ : 𝔼) → Gr κ κ

infix:30 " ⇝ " => Grades.Gr
infixl:70 " ∙ " => Grades.seq

instance [Grades 𝔼] {κ₁ κ₂ : 𝔼} : LE (κ₁ ⇝ κ₂) := ⟨Grades.le⟩
instance [Grades 𝔼] {κ : 𝔼} : OfNat (κ ⇝ κ) 1 := ⟨Grades.one κ⟩

class TPoMonoid (𝔼 : Type) extends Grades 𝔼 where
  le_refl  {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : e ≤ e
  le_trans {κ₁ κ₂ : 𝔼} {e₁ e₂ e₃ : κ₁ ⇝ κ₂} : e₁ ≤ e₂ → e₂ ≤ e₃ → e₁ ≤ e₃
  le_anti  {κ₁ κ₂ : 𝔼} {e₁ e₂ : κ₁ ⇝ κ₂} : e₁ ≤ e₂ → e₂ ≤ e₁ → e₁ = e₂
  assoc    {κ₁ κ₂ κ₃ κ₄ : 𝔼} {e₁ : κ₁ ⇝ κ₂} {e₂ : κ₂ ⇝ κ₃} {e₃ : κ₃ ⇝ κ₄} :
    (e₁ ∙ e₂) ∙ e₃ = e₁ ∙ (e₂ ∙ e₃)
  unitL    {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : 1 ∙ e = e
  unitR    {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : e ∙ 1 = e
  monoL    {κ₁ κ₂ κ₃ : 𝔼} {e : κ₁ ⇝ κ₂} {e₁ e₂ : κ₂ ⇝ κ₃} : e₁ ≤ e₂ → e ∙ e₁ ≤ e ∙ e₂
  monoR    {κ₁ κ₂ κ₃ : 𝔼} {e₁ e₂ : κ₁ ⇝ κ₂} {e : κ₂ ⇝ κ₃} : e₁ ≤ e₂ → e₁ ∙ e ≤ e₂ ∙ e

open TPoMonoid

variable {𝔼 : Type} {κ₁ κ₂ : 𝔼}

instance [TPoMonoid 𝔼] : Trans (α := κ₁ ⇝ κ₂) (· ≤ ·) (· ≤ ·) (· ≤ ·) := ⟨le_trans⟩

inductive MayStop [Grades 𝔼] : {κ₁ κ₂ : 𝔼} → (κ₁ ⇝ κ₂) → Prop where
  | intro {κ : 𝔼} {e : κ ⇝ κ} : 1 ≤ e → MayStop e

theorem MayStop.input_eq [Grades 𝔼] {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : MayStop e → κ₁ = κ₂
  | .intro _ => rfl

theorem le_of_seq_le [TPoMonoid 𝔼] {g e : κ₁ ⇝ κ₂} {e' : κ₂ ⇝ κ₂} : 1 ≤ e' → g ∙ e' ≤ e → g ≤ e :=
  fun h hg => unitR (e := g) ▸ le_trans (monoL h) hg

structure Ops (O 𝔼 : Type) where
  dom : O → 𝔼
  cod : O → 𝔼

structure Sig (O 𝔼 : Type) [Grades 𝔼] extends Ops O 𝔼 where
  gr : (o : O) → dom o ⇝ cod o

inductive Word (S : Ops O 𝔼) : 𝔼 → 𝔼 → Type where
  | nil  {κ : 𝔼} : Word S κ κ
  | cons {κ : 𝔼} (o : O) : Word S (S.cod o) κ → Word S (S.dom o) κ

def Word.toList {S : Ops O 𝔼} {κ₁ κ₂ : 𝔼} : Word S κ₁ κ₂ → List O
  | nil => []
  | cons o w => o :: w.toList

def Word.gr [Grades 𝔼] {S : Sig O 𝔼} {κ₁ κ₂ : 𝔼} : Word S.toOps κ₁ κ₂ → (κ₁ ⇝ κ₂)
  | nil => 1
  | cons o w => S.gr o ∙ w.gr

def Sig.GrSeqLe [Grades 𝔼] (S : Sig O 𝔼) (w : List O) {κ₁ κ κ₂ : 𝔼} (e' : κ ⇝ κ₂) (e : κ₁ ⇝ κ₂) : Prop :=
  ∃ v : Word S.toOps κ₁ κ, v.toList = w ∧ v.gr ∙ e' ≤ e

def Sig.GrLe [Grades 𝔼] (S : Sig O 𝔼) (w : List O) {κ₁ κ₂ : 𝔼} (e : κ₁ ⇝ κ₂) : Prop :=
  ∃ v : Word S.toOps κ₁ κ₂, v.toList = w ∧ v.gr ≤ e

theorem Word.cons_inv {S : Ops O 𝔼} : (v : Word S κ₁ κ₂) → v.toList = o :: w →
    S.dom o = κ₁ ∧ ∃ v' : Word S (S.cod o) κ₂, v'.toList = w
  | .cons _ v', h => by cases h; exact ⟨rfl, v', rfl⟩
