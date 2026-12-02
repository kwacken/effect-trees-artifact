-- App. A: monadic PCF, λM
import GradeSound.Recipe
import GradeSound.Utils.Syntax

namespace MPCF

---------------------------------------- Syntax ----------------------------------------

inductive Ty : Type where
  | nat
  | arr (τ σ : Ty)
  | mon (τ : Ty)

open Ty

scoped infixr:70 " ⇒ " => Ty.arr

set_option hygiene false in
scoped notation:50 O " ⨟ " Γ " ⊢ " τ:51 => MPCF.Tm O Γ τ

inductive Tm (O : Type) : Ctx Ty → Ty → Type where
  | var  : Γ ∋ τ → O ⨟ Γ ⊢ τ
  | lit  : Nat → O ⨟ Γ ⊢ nat
  | succ : O ⨟ Γ ⊢ nat → O ⨟ Γ ⊢ nat
  | pred : O ⨟ Γ ⊢ nat → O ⨟ Γ ⊢ nat
  | ifz  : O ⨟ Γ ⊢ nat → O ⨟ Γ ⊢ τ → O ⨟ Γ ⊢ τ → O ⨟ Γ ⊢ τ
  | lam  : O ⨟ Γ ▹ τ ⊢ σ → O ⨟ Γ ⊢ τ ⇒ σ
  | app  : O ⨟ Γ ⊢ τ ⇒ σ → O ⨟ Γ ⊢ τ → O ⨟ Γ ⊢ σ
  | op   : O → O ⨟ Γ ⊢ nat → O ⨟ Γ ⊢ mon nat
  | ret  : O ⨟ Γ ⊢ τ → O ⨟ Γ ⊢ mon τ
  | bnd  : O ⨟ Γ ⊢ mon τ → O ⨟ Γ ▹ τ ⊢ mon σ → O ⨟ Γ ⊢ mon σ
  | fix  : O ⨟ Γ ▹ mon τ ⊢ mon τ → O ⨟ Γ ⊢ mon τ

@[app_unexpander Tm] def Tm.unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $O $Γ $τ) => `($O ⨟ $Γ ⊢ $τ)
  | _ => throw ()

open Tm

def Tm.rename : O ⨟ Δ ⊢ τ → Ren Γ Δ → O ⨟ Γ ⊢ τ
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

instance : Syntax (Tm O) := ⟨var, Tm.rename⟩

def Tm.subst : O ⨟ Δ ⊢ τ → Subst (Tm O) Γ Δ → O ⨟ Γ ⊢ τ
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

instance : Substitute (Tm O) := ⟨Tm.subst⟩

---------------------------------------- Semantics ----------------------------------------

@[reducible] def Ty.I (O : Type) : Ty → Type
  | nat   => O ⨟ • ⊢ nat
  | τ ⇒ σ => O ⨟ • ⊢ τ ⇒ σ
  | mon τ => Free O (O ⨟ • ⊢ mon τ)

def pureI : {τ : Ty} → O ⨟ • ⊢ τ → τ.I O
  | nat,   M => M
  | _ ⇒ _, M => M
  | mon _, M => .leaf M

theorem pureI_nat (M : O ⨟ • ⊢ nat) : pureI M = M := rfl
theorem pureI_arr (M : O ⨟ • ⊢ τ ⇒ σ) : pureI M = M := rfl
theorem pureI_mon (M : O ⨟ • ⊢ mon τ) : pureI M = .leaf M := rfl

def spure (M : O ⨟ • ⊢ τ) : Option (τ.I O) := some (pureI M)

def cong (k : O ⨟ • ⊢ σ → O ⨟ • ⊢ τ) : Option (O ⨟ • ⊢ σ) → Option (τ.I O) :=
  Option.map (pureI ∘ k)

mutual

def step : O ⨟ • ⊢ τ → Option (τ.I O)
  | lit _ => none
  | lam _ => none
  | ret _ => none

  | succ (lit n)          => spure (lit (n + 1))
  | pred (lit n)          => spure (lit (n - 1))
  | ifz (lit 0) M _       => spure M
  | ifz (lit (_ + 1)) _ N => spure N
  | app (lam M) N         => spure M[N]
  | fix M                 => spure M[fix M]

  | succ M    => cong succ (step M)
  | pred M    => cong pred (step M)
  | ifz M N P => cong (ifz · N P) (step M)
  | app M N   => cong (app · N) (step M)

  | op o M => match M with
    | lit n => some (.node o n (.leaf ∘ ret ∘ lit))
    | M     => cong (op o) (step M)

  | bnd M N => stepBnd M N
termination_by M => (sizeOf M, 1)

def stepBnd : O ⨟ • ⊢ mon τ → O ⨟ • ▹ τ ⊢ mon σ → Option (Free O (O ⨟ • ⊢ mon σ))
  | ret M, N => spure N[M]
  | M,     N => (fun t => t >>= fun M' => .leaf (bnd M' N)) <$> step M
termination_by M => (sizeOf M, 2)

end

def Tm.Value : O ⨟ Γ ⊢ τ → Prop
  | lit _ => True
  | lam _ => True
  | ret _ => True
  | var _ | succ _ | pred _ | ifz .. | app .. | op .. | bnd .. | fix _ => False

theorem Tm.Value.nat : {M : O ⨟ Γ ⊢ nat} → Value M → ∃ n, M = .lit n
  | .lit n, _ => ⟨n, rfl⟩

theorem Tm.Value.arr : {M : O ⨟ Γ ⊢ τ ⇒ σ} → Value M → ∃ N, M = .lam N
  | .lam N, _ => ⟨N, rfl⟩

theorem progress (M : O ⨟ • ⊢ τ) : step M = none ↔ M.Value := by
  induction τ, M using step.induct (motive2 := fun τ σ M N => stepBnd M N ≠ none) <;>
    simp_all [step, stepBnd, spure, cong, Tm.Value] <;> intro h <;>
    first
      | (obtain ⟨n, rfl⟩ := Tm.Value.nat h; cases n <;> simp_all; done)
      | (obtain ⟨_, rfl⟩ := Tm.Value.arr h; simp_all; done)
      | (cases ‹O ⨟ • ⊢ mon _› <;> simp_all [Tm.Value] <;> solve_by_elim [HEq.rfl])

def U (O : Type) (τ : Ty) : Step O (O ⨟ • ⊢ mon τ) where
  Value := Tm.Value
  step  := step

def step' (M : O ⨟ • ⊢ τ) : τ.I O := (step M).getD (pureI M)

def Ty.run : (τ : Ty) → Nat → O ⨟ • ⊢ τ → τ.I O
  | nat,   n, M => n.repeat step' M
  | _ ⇒ _, n, M => n.repeat step' M
  | mon σ, n, M => (U O σ).run n M

instance : Run (O ⨟ • ⊢ τ) (τ.I O) := ⟨τ.run⟩

def Ty.Leaves : (τ : Ty) → τ.I O → (∀ {σ}, O ⨟ • ⊢ σ → Prop) → Prop
  | nat,   M, P => P M
  | _ ⇒ _, M, P => P M
  | mon _, t, P => ∀ w L, (w, L) ∈ Tr t → P L

theorem value_or_steps (L : O ⨟ • ⊢ τ) : L.Value ∨ step L ≠ none := by
  cases h : step L
  · exact .inl ((progress L).mp h)
  · exact .inr nofun

theorem type_soundness (M : O ⨟ • ⊢ τ) : τ.Leaves (I^n M) fun L => L.Value ∨ step L ≠ none := by
  cases τ <;> first | exact value_or_steps _ | exact fun _ L _ => value_or_steps L

end MPCF
