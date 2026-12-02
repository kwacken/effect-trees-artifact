-- App. B: grade quantification, λG∀
import GradeSound.Recipe
import GradeSound.Utils.Syntax

namespace PGPCF

open TPoMonoid

variable {𝔼 : Type} [TPoMonoid 𝔼]

---------------------------------------- Syntax ----------------------------------------

inductive Ty (𝔼 : Type) [Grades 𝔼] : Type where
  | nat
  | arr (τ σ : Ty 𝔼)
  | mon {κ₁ κ₂ : 𝔼} (e : κ₁ ⇝ κ₂) (τ : Ty 𝔼)
  | all {κ₁ κ₂ : 𝔼} (A : (κ₁ ⇝ κ₂) → Ty 𝔼)
  | ex  {κ₁ κ₂ : 𝔼} (A : (κ₁ ⇝ κ₂) → Ty 𝔼)

open Ty

scoped infixr:70 " ⇒ " => Ty.arr

set_option hygiene false in
scoped notation:50 S " ⨟ " Γ " ⊢ " τ:51 => PGPCF.Tm S Γ τ

inductive Tm (S : Sig O 𝔼) : Ctx (Ty 𝔼) → Ty 𝔼 → Type where
  | var  : Γ ∋ τ → S ⨟ Γ ⊢ τ
  | lit  : Nat → S ⨟ Γ ⊢ nat
  | succ : S ⨟ Γ ⊢ nat → S ⨟ Γ ⊢ nat
  | pred : S ⨟ Γ ⊢ nat → S ⨟ Γ ⊢ nat
  | ifz  : S ⨟ Γ ⊢ nat → S ⨟ Γ ⊢ τ → S ⨟ Γ ⊢ τ → S ⨟ Γ ⊢ τ
  | lam  : S ⨟ Γ ▹ τ ⊢ σ → S ⨟ Γ ⊢ τ ⇒ σ
  | app  : S ⨟ Γ ⊢ τ ⇒ σ → S ⨟ Γ ⊢ τ → S ⨟ Γ ⊢ σ
  | op   : (o : O) → S ⨟ Γ ⊢ nat → S ⨟ Γ ⊢ mon (S.gr o) nat
  | ret  {κ : 𝔼} : S ⨟ Γ ⊢ τ → S ⨟ Γ ⊢ mon (1 : κ ⇝ κ) τ
  | bnd  {κ₁ κ₂ κ₃ : 𝔼} {e₁ : κ₁ ⇝ κ₂} {e₂ : κ₂ ⇝ κ₃} :
         S ⨟ Γ ⊢ mon e₁ τ → S ⨟ Γ ▹ τ ⊢ mon e₂ σ → S ⨟ Γ ⊢ mon (e₁ ∙ e₂) σ
  | fix  {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : S ⨟ Γ ▹ mon e τ ⊢ mon e τ → S ⨟ Γ ⊢ mon e τ
  | coe  {κ₁ κ₂ : 𝔼} {e₁ e₂ : κ₁ ⇝ κ₂} : e₁ ≤ e₂ → S ⨟ Γ ⊢ mon e₁ τ → S ⨟ Γ ⊢ mon e₂ τ
  | gen    {κ₁ κ₂ : 𝔼} {A : (κ₁ ⇝ κ₂) → Ty 𝔼} : ((e : κ₁ ⇝ κ₂) → S ⨟ Γ ⊢ A e) → S ⨟ Γ ⊢ all A
  | inst   {κ₁ κ₂ : 𝔼} {A : (κ₁ ⇝ κ₂) → Ty 𝔼} : S ⨟ Γ ⊢ all A → (e : κ₁ ⇝ κ₂) → A e = τ → S ⨟ Γ ⊢ τ
  | pack   {κ₁ κ₂ : 𝔼} {A : (κ₁ ⇝ κ₂) → Ty 𝔼} : (e : κ₁ ⇝ κ₂) → S ⨟ Γ ⊢ A e → S ⨟ Γ ⊢ ex A
  | unpack {κ₁ κ₂ : 𝔼} {A : (κ₁ ⇝ κ₂) → Ty 𝔼} :
           S ⨟ Γ ⊢ ex A → ((e : κ₁ ⇝ κ₂) → S ⨟ Γ ▹ A e ⊢ σ) → S ⨟ Γ ⊢ σ

@[app_unexpander Tm] def Tm.unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $S $Γ $τ) => `($S ⨟ $Γ ⊢ $τ)
  | _ => throw ()

open Tm

variable {S : Sig O 𝔼}

def Tm.rename : S ⨟ Δ ⊢ τ → Ren Γ Δ → S ⨟ Γ ⊢ τ
  | var x,     ρ => var (ρ x)
  | lit n,     _ => lit n
  | succ M,    ρ => succ (M.rename ρ)
  | pred M,    ρ => pred (M.rename ρ)
  | ifz M N P, ρ => ifz (M.rename ρ) (N.rename ρ) (P.rename ρ)
  | lam M,     ρ => lam (M.rename ρ.lift)
  | app M N,   ρ => app (M.rename ρ) (N.rename ρ)
  | op o M,    ρ => op o (M.rename ρ)
  | ret M,     ρ => ret (M.rename ρ)
  | bnd M N,   ρ => bnd (M.rename ρ) (N.rename ρ.lift)
  | fix M,     ρ => fix (M.rename ρ.lift)
  | coe p M,   ρ => coe p (M.rename ρ)
  | gen M,      ρ => gen fun e => (M e).rename ρ
  | inst M e h, ρ => inst (M.rename ρ) e h
  | pack e M,   ρ => pack e (M.rename ρ)
  | unpack M N, ρ => unpack (M.rename ρ) fun e => (N e).rename ρ.lift

instance : Syntax (Tm S) := ⟨var, Tm.rename⟩

def Tm.subst : S ⨟ Δ ⊢ τ → Subst (Tm S) Γ Δ → S ⨟ Γ ⊢ τ
  | var x,     σ => σ x
  | lit n,     _ => lit n
  | succ M,    σ => succ (M.subst σ)
  | pred M,    σ => pred (M.subst σ)
  | ifz M N P, σ => ifz (M.subst σ) (N.subst σ) (P.subst σ)
  | lam M,     σ => lam (M.subst σ.lift)
  | app M N,   σ => app (M.subst σ) (N.subst σ)
  | op o M,    σ => op o (M.subst σ)
  | ret M,     σ => ret (M.subst σ)
  | bnd M N,   σ => bnd (M.subst σ) (N.subst σ.lift)
  | fix M,     σ => fix (M.subst σ.lift)
  | coe p M,   σ => coe p (M.subst σ)
  | gen M,      σ => gen fun e => (M e).subst σ
  | inst M e h, σ => inst (M.subst σ) e h
  | pack e M,   σ => pack e (M.subst σ)
  | unpack M N, σ => unpack (M.subst σ) fun e => (N e).subst σ.lift

instance : Substitute (Tm S) := ⟨Tm.subst⟩

---------------------------------------- Semantics ----------------------------------------

abbrev Graded (S : Sig O 𝔼) (τ : Ty 𝔼) ⦃κ₁ κ₂ : 𝔼⦄ (e : κ₁ ⇝ κ₂) : Type := S ⨟ • ⊢ mon e τ

instance : _root_.Graded (Graded S τ) := ⟨fun p M => .coe p M⟩

@[reducible] def Ty.I (S : Sig O 𝔼) : Ty 𝔼 → Type
  | nat     => S ⨟ • ⊢ nat
  | τ ⇒ σ   => S ⨟ • ⊢ τ ⇒ σ
  | mon e τ => FreeE S (Graded S τ) e
  | all A   => S ⨟ • ⊢ all A
  | ex A    => S ⨟ • ⊢ ex A

def pureI : {τ : Ty 𝔼} → S ⨟ • ⊢ τ → τ.I S
  | nat,     M => M
  | _ ⇒ _,   M => M
  | mon _ _, M => .leaf M
  | all _,   M => M
  | ex _,    M => M

theorem pureI_nat (M : S ⨟ • ⊢ nat) : pureI M = M := rfl
theorem pureI_arr (M : S ⨟ • ⊢ τ ⇒ σ) : pureI M = M := rfl
theorem pureI_mon {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} (M : S ⨟ • ⊢ mon e τ) : pureI M = .leaf M := rfl

def spure (M : S ⨟ • ⊢ τ) : Option (τ.I S) := some (pureI M)

def cong (k : S ⨟ • ⊢ σ → S ⨟ • ⊢ τ) : Option (S ⨟ • ⊢ σ) → Option (τ.I S) :=
  Option.map (pureI ∘ k)

mutual

def step : S ⨟ • ⊢ τ → Option (τ.I S)
  | lit _ => none
  | lam _ => none
  | ret _ => none
  | gen _ => none
  | pack .. => none

  | succ (lit n)          => spure (lit (n + 1))
  | pred (lit n)          => spure (lit (n - 1))
  | ifz (lit 0) M _       => spure M
  | ifz (lit (_ + 1)) _ N => spure N
  | app (lam M) N         => spure M[N]
  | fix M                 => spure M[fix M]

  | coe p M => .coerce p <$> step M

  | succ M    => cong succ (step M)
  | pred M    => cong pred (step M)
  | ifz M N P => cong (ifz · N P) (step M)
  | app M N   => cong (app · N) (step M)

  | op o M => match M with
    | lit n => some ((FreeE.node o n (.leaf ∘ ret ∘ lit)).cast unitR)
    | M     => cong (op o) (step M)

  | inst M e h => match M with
    | gen M => spure (h ▸ M e)
    | M     => cong (inst · e h) (step M)

  | unpack M N => match M with
    | pack e M => spure (N e)[M]
    | M        => cong (unpack · N) (step M)

  | bnd M N => stepBnd M N
termination_by M => (sizeOf M, 1)

def stepBnd {κ₁ κ₂ κ₃ : 𝔼} {e₁ : κ₁ ⇝ κ₂} {e₂ : κ₂ ⇝ κ₃} :
    S ⨟ • ⊢ mon e₁ τ → S ⨟ • ▹ τ ⊢ mon e₂ σ → Option (FreeE S (Graded S σ) (e₁ ∙ e₂))
  | ret M,   N => some ((FreeE.leaf N[M]).cast unitL.symm)
  | coe p M, N => .coerce (monoR p) <$> stepBnd M N
  | M,       N => (fun t => t >>= fun M' => .leaf (bnd M' N)) <$> step M
termination_by M => (sizeOf M, 2)

end

def Tm.Value : S ⨟ Γ ⊢ τ → Prop
  | lit _   => True
  | lam _   => True
  | ret _   => True
  | gen _   => True
  | pack .. => True
  | coe _ M => Value M
  | var _ | succ _ | pred _ | ifz .. | app .. | op .. | bnd .. | fix _ | inst .. | unpack .. => False

theorem Tm.Value.mayStop {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : (V : S ⨟ Γ ⊢ mon e τ) → Value V → MayStop e
  | ret _,   _ => .intro le_refl
  | coe p V, h => by cases Tm.Value.mayStop V h with | intro h1 => exact .intro (le_trans h1 p)

theorem Tm.Value.nat : {M : S ⨟ Γ ⊢ nat} → Value M → ∃ n, M = .lit n
  | .lit n, _ => ⟨n, rfl⟩

theorem Tm.Value.arr : {M : S ⨟ Γ ⊢ τ ⇒ σ} → Value M → ∃ N, M = .lam N
  | .lam N, _ => ⟨N, rfl⟩

theorem Tm.Value.all {κ₁ κ₂ : 𝔼} {A : (κ₁ ⇝ κ₂) → Ty 𝔼} : {M : S ⨟ Γ ⊢ all A} → Value M → ∃ N, M = .gen N
  | .gen N, _ => ⟨N, rfl⟩

theorem Tm.Value.ex {κ₁ κ₂ : 𝔼} {A : (κ₁ ⇝ κ₂) → Ty 𝔼} : {M : S ⨟ Γ ⊢ ex A} → Value M → ∃ e N, M = .pack e N
  | .pack e N, _ => ⟨e, N, rfl⟩

theorem progress (M : S ⨟ • ⊢ τ) : step M = none ↔ M.Value := by
  induction τ, M using step.induct (motive2 := fun τ σ κ₁ κ₂ κ₃ e₁ e₂ M N => stepBnd M N ≠ none) <;>
    simp_all [step, stepBnd, spure, cong, Tm.Value] <;> intro h <;>
    first
      | (obtain ⟨n, rfl⟩ := Tm.Value.nat h; cases n <;> simp_all; done)
      | (obtain ⟨_, rfl⟩ := Tm.Value.arr h; simp_all; done)
      | (obtain ⟨_, rfl⟩ := Tm.Value.all h; simp_all; done)
      | (obtain ⟨_, _, rfl⟩ := Tm.Value.ex h; exfalso; solve_by_elim)
      | (cases ‹S ⨟ • ⊢ mon _ _› <;> simp_all [Tm.Value] <;> solve_by_elim [HEq.rfl])

def G (S : Sig O 𝔼) (τ : Ty 𝔼) : GradeStep S (Graded S τ) where
  Value   := Value
  mayStop := Tm.Value.mayStop
  step    := step

def step' (M : S ⨟ • ⊢ τ) : τ.I S := (step M).getD (pureI M)

def Ty.run : (τ : Ty 𝔼) → Nat → S ⨟ • ⊢ τ → τ.I S
  | nat,     n, M => n.repeat step' M
  | _ ⇒ _,   n, M => n.repeat step' M
  | mon _ σ, n, M => (G S σ).run n M
  | all _,   n, M => n.repeat step' M
  | ex _,    n, M => n.repeat step' M

instance : Run (S ⨟ • ⊢ τ) (τ.I S) := ⟨τ.run⟩

def Ty.Leaves : (τ : Ty 𝔼) → τ.I S → (∀ {σ}, S ⨟ • ⊢ σ → Prop) → Prop
  | nat,     M, P => P M
  | _ ⇒ _,   M, P => P M
  | mon _ _, t, P => ∀ w L, (w, L) ∈ Tr ⌊t⌋ → P L.L
  | all _,   M, P => P M
  | ex _,    M, P => P M

theorem value_or_steps (L : S ⨟ • ⊢ τ) : L.Value ∨ step L ≠ none := by
  cases h : step L
  · exact .inl ((progress L).mp h)
  · exact .inr nofun

theorem type_soundness (M : S ⨟ • ⊢ τ) : τ.Leaves (I^n M) fun L => L.Value ∨ step L ≠ none := by
  cases τ <;> first | exact value_or_steps _ | exact fun _ L _ => value_or_steps L.L

local notation:50 "gr " w:max " ∙ " e':max " ≤ " e:51 => Sig.GrSeqLe S w e' e
local notation:50 "gr " w:max " ≤ " e:51 => Sig.GrLe S w e

theorem grade_bound {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} {w : List O} {L : Leaf (Graded S τ) κ₂} (M : S ⨟ • ⊢ mon e τ)
    (h : (w, L) ∈ Tr ⌊I^n M⌋) :
    (gr w ∙ L.e ≤ e) ∧ (L.L.Value → gr w ≤ e) :=
  (G S τ).run_bound M h

end PGPCF
