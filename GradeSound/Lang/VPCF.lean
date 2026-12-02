-- App. C: call-by-value PCF with operations, λV
import GradeSound.Recipe
import GradeSound.Utils.Syntax

namespace VPCF

---------------------------------------- Syntax ----------------------------------------

inductive Ty : Type where
  | nat
  | arr (τ σ : Ty)

open Ty

scoped infixr:70 " ⇒ " => Ty.arr

set_option hygiene false in
scoped notation:50 O " ⨟ " Γ " ⊢ " τ:51 => VPCF.Tm O Γ τ

inductive Tm (O : Type) : Ctx Ty → Ty → Type where
  | var  : Γ ∋ τ → O ⨟ Γ ⊢ τ
  | lit  : Nat → O ⨟ Γ ⊢ nat
  | succ : O ⨟ Γ ⊢ nat → O ⨟ Γ ⊢ nat
  | pred : O ⨟ Γ ⊢ nat → O ⨟ Γ ⊢ nat
  | ifz  : O ⨟ Γ ⊢ nat → O ⨟ Γ ⊢ τ → O ⨟ Γ ⊢ τ → O ⨟ Γ ⊢ τ
  | lam  : O ⨟ Γ ▹ τ ⊢ σ → O ⨟ Γ ⊢ τ ⇒ σ
  | app  : O ⨟ Γ ⊢ τ ⇒ σ → O ⨟ Γ ⊢ τ → O ⨟ Γ ⊢ σ
  | op   : O → O ⨟ Γ ⊢ nat → O ⨟ Γ ⊢ nat
  | fix  : O ⨟ Γ ▹ τ ⇒ σ ▹ τ ⊢ σ → O ⨟ Γ ⊢ τ ⇒ σ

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
  | fix M,     ρ => fix (M.rename ρ.lift.lift)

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
  | fix M,     σ => fix (M.subst σ.lift.lift)

instance : Substitute (Tm O) := ⟨Tm.subst⟩

def Tm.subst₂ (M : O ⨟ Γ ▹ τ₁ ▹ τ₂ ⊢ σ) (F : O ⨟ Γ ⊢ τ₁) (V : O ⨟ Γ ⊢ τ₂) : O ⨟ Γ ⊢ σ :=
  M.subst ((Subst.id.ext F).ext V)

---------------------------------------- Semantics ----------------------------------------

def spure (M : O ⨟ • ⊢ τ) : Option (Free O (O ⨟ • ⊢ τ)) := some (.leaf M)

def cong (k : O ⨟ • ⊢ σ → O ⨟ • ⊢ τ) : Option (Free O (O ⨟ • ⊢ σ)) → Option (Free O (O ⨟ • ⊢ τ)) :=
  Option.map (· >>= fun M' => .leaf (k M'))

def perform (o : O) (n : Nat) : Free O (O ⨟ • ⊢ nat) := .node o n (.leaf ∘ lit)

mutual

def step : O ⨟ • ⊢ τ → Option (Free O (O ⨟ • ⊢ τ))
  | lit _     => none
  | lam _     => none
  | fix _     => none
  | succ M    => stepSucc M
  | pred M    => stepPred M
  | ifz M N P => stepIfz M N P
  | op o M    => stepOp (perform o) (op o) M
  | app M N   => stepApp M N
termination_by M => (sizeOf M, 2)

def stepSucc : O ⨟ • ⊢ nat → Option (Free O (O ⨟ • ⊢ nat))
  | lit n => spure (lit (n + 1))
  | M     => cong succ (step M)
termination_by M => (sizeOf M, 3)

def stepPred : O ⨟ • ⊢ nat → Option (Free O (O ⨟ • ⊢ nat))
  | lit n => spure (lit (n - 1))
  | M     => cong pred (step M)
termination_by M => (sizeOf M, 3)

def stepIfz : O ⨟ • ⊢ nat → O ⨟ • ⊢ τ → O ⨟ • ⊢ τ → Option (Free O (O ⨟ • ⊢ τ))
  | lit 0,       N, _ => spure N
  | lit (_ + 1), _, P => spure P
  | M,           N, P => cong (ifz · N P) (step M)
termination_by M => (sizeOf M, 3)

def stepOp (perform : Nat → Free O (O ⨟ • ⊢ nat)) (F : O ⨟ • ⊢ nat → O ⨟ • ⊢ nat) :
    O ⨟ • ⊢ nat → Option (Free O (O ⨟ • ⊢ nat))
  | lit n => some (perform n)
  | M     => cong F (step M)
termination_by M => (sizeOf M, 3)

def stepApp : O ⨟ • ⊢ τ ⇒ σ → O ⨟ • ⊢ τ → Option (Free O (O ⨟ • ⊢ σ))
  | lam M, N => stepArg (fun V => M[V]) (lam M) N
  | fix M, N => stepArg (fun V => M.subst₂ (fix M) V) (fix M) N
  | M,     N => cong (app · N) (step M)
termination_by M N => (sizeOf (app M N), 1)

def stepArg (β : O ⨟ • ⊢ τ → O ⨟ • ⊢ σ) (V : O ⨟ • ⊢ τ ⇒ σ) : O ⨟ • ⊢ τ → Option (Free O (O ⨟ • ⊢ σ))
  | lit n => spure (β (lit n))
  | lam M => spure (β (lam M))
  | fix M => spure (β (fix M))
  | N     => cong (app V ·) (step N)
termination_by N => (sizeOf N, 3)

end

def Tm.Value : O ⨟ Γ ⊢ τ → Prop
  | lit _ | lam _ | fix _ => True
  | var _ | succ _ | pred _ | ifz .. | app .. | op .. => False

def U (O : Type) (τ : Ty) : Step O (O ⨟ • ⊢ τ) where
  Value := Tm.Value
  step  := step

instance : Run (O ⨟ • ⊢ τ) (Free O (O ⨟ • ⊢ τ)) := ⟨(U O τ).run⟩

end VPCF
