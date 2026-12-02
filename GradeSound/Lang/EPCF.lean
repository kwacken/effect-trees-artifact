-- App. C: effectful PCF, λE
import GradeSound.Recipe
import GradeSound.Utils.Syntax

namespace EPCF

open TPoMonoid

variable {𝔼 : Type} [TPoMonoid 𝔼] {O : Type}

---------------------------------------- Syntax ----------------------------------------

inductive Ty (𝔼 : Type) [Grades 𝔼] : Type where
  | nat
  | arr {κ₁ κ₂ : 𝔼} (τ : Ty 𝔼) (e : κ₁ ⇝ κ₂) (σ : Ty 𝔼)

open Ty

scoped notation:70 τ:71 " ⇒[" e "] " σ:70 => Ty.arr τ e σ

set_option hygiene false in
scoped notation:50 S " ⨟ " Γ " ⊢ " τ:max " ! " e:51 => EPCF.Tm S Γ τ e

inductive Tm (S : Sig O 𝔼) : Ctx (Ty 𝔼) → Ty 𝔼 → {κ₁ κ₂ : 𝔼} → (κ₁ ⇝ κ₂) → Type where
  | var  {κ : 𝔼} : Γ ∋ τ → S ⨟ Γ ⊢ τ ! (1 : κ ⇝ κ)
  | lit  {κ : 𝔼} : Nat → S ⨟ Γ ⊢ nat ! (1 : κ ⇝ κ)
  | succ {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : S ⨟ Γ ⊢ nat ! e → S ⨟ Γ ⊢ nat ! e
  | pred {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : S ⨟ Γ ⊢ nat ! e → S ⨟ Γ ⊢ nat ! e
  | ifz  {κ₁ κ₂ κ₃ : 𝔼} {e₁ : κ₁ ⇝ κ₂} {e₂ : κ₂ ⇝ κ₃} :
         S ⨟ Γ ⊢ nat ! e₁ → S ⨟ Γ ⊢ τ ! e₂ → S ⨟ Γ ⊢ τ ! e₂ → S ⨟ Γ ⊢ τ ! e₁ ∙ e₂
  | lam  {κ κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : S ⨟ Γ ▹ τ ⊢ σ ! e → S ⨟ Γ ⊢ (τ ⇒[e] σ) ! (1 : κ ⇝ κ)
  | app  {κ₁ κ₂ κ₃ κ₄ : 𝔼} {e₁ : κ₁ ⇝ κ₂} {e₂ : κ₂ ⇝ κ₃} {e : κ₃ ⇝ κ₄} :
         S ⨟ Γ ⊢ (τ ⇒[e] σ) ! e₁ → S ⨟ Γ ⊢ τ ! e₂ → S ⨟ Γ ⊢ σ ! e₁ ∙ (e₂ ∙ e)
  | op   (o : O) {κ : 𝔼} {e : κ ⇝ S.dom o} : S ⨟ Γ ⊢ nat ! e → S ⨟ Γ ⊢ nat ! e ∙ S.gr o
  | fix  {κ κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : S ⨟ Γ ▹ (τ ⇒[e] σ) ▹ τ ⊢ σ ! e → S ⨟ Γ ⊢ (τ ⇒[e] σ) ! (1 : κ ⇝ κ)
  | coe  {κ₁ κ₂ : 𝔼} {e₁ e₂ : κ₁ ⇝ κ₂} : e₁ ≤ e₂ → S ⨟ Γ ⊢ τ ! e₁ → S ⨟ Γ ⊢ τ ! e₂

@[app_unexpander Tm] def Tm.unexpand : Lean.PrettyPrinter.Unexpander
  | `($_ $S $Γ $τ $e) => `($S ⨟ $Γ ⊢ $τ ! $e)
  | _ => throw ()

open Tm

variable {S : Sig O 𝔼}

def Tm.rename {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : S ⨟ Δ ⊢ τ ! e → Ren Γ Δ → S ⨟ Γ ⊢ τ ! e
  | var x,     ρ => var (ρ x)
  | lit n,     _ => lit n
  | succ M,    ρ => succ (M.rename ρ)
  | pred M,    ρ => pred (M.rename ρ)
  | ifz M N P, ρ => ifz (M.rename ρ) (N.rename ρ) (P.rename ρ)
  | lam M,     ρ => lam (M.rename ρ.lift)
  | app M N,   ρ => app (M.rename ρ) (N.rename ρ)
  | op o M,    ρ => op o (M.rename ρ)
  | fix M,     ρ => fix (M.rename ρ.lift.lift)
  | coe p M,   ρ => coe p (M.rename ρ)

abbrev Val (S : Sig O 𝔼) (Γ : Ctx (Ty 𝔼)) (τ : Ty 𝔼) : Type := ∀ {κ : 𝔼}, S ⨟ Γ ⊢ τ ! (1 : κ ⇝ κ)

instance : Syntax (Val S) := ⟨fun x => var x, fun V ρ => V.rename ρ⟩

def Tm.subst {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : S ⨟ Δ ⊢ τ ! e → Subst (Val S) Γ Δ → S ⨟ Γ ⊢ τ ! e
  | var x,     σ => σ x
  | lit n,     _ => lit n
  | succ M,    σ => succ (M.subst σ)
  | pred M,    σ => pred (M.subst σ)
  | ifz M N P, σ => ifz (M.subst σ) (N.subst σ) (P.subst σ)
  | lam M,     σ => lam (M.subst σ.lift)
  | app M N,   σ => app (M.subst σ) (N.subst σ)
  | op o M,    σ => op o (M.subst σ)
  | fix M,     σ => fix (M.subst σ.lift.lift)
  | coe p M,   σ => coe p (M.subst σ)

instance {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : GetElem (S ⨟ Γ ▹ τ ⊢ σ ! e) (Val S Γ τ) (S ⨟ Γ ⊢ σ ! e) (fun _ _ => True) where
  getElem M V _ := M.subst (Subst.id.ext V)

def Tm.subst₂ {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} (M : S ⨟ Γ ▹ τ₁ ▹ τ₂ ⊢ σ ! e) (F : Val S Γ τ₁) (V : Val S Γ τ₂) :
    S ⨟ Γ ⊢ σ ! e :=
  M.subst ((Subst.id.ext @F).ext @V)

---------------------------------------- Semantics ----------------------------------------

abbrev Graded (S : Sig O 𝔼) (τ : Ty 𝔼) ⦃κ₁ κ₂ : 𝔼⦄ (e : κ₁ ⇝ κ₂) : Type := S ⨟ • ⊢ τ ! e

instance : _root_.Graded (Graded S τ) := ⟨fun p M => .coe p M⟩

def cong {κ₁ κ₂ κ₃ : 𝔼} {e₁ : κ₁ ⇝ κ₂} {e₂ : κ₂ ⇝ κ₃}
    (k : ∀ {κ} {e' : κ ⇝ κ₂}, S ⨟ • ⊢ σ ! e' → S ⨟ • ⊢ τ ! e' ∙ e₂) :
    Option (FreeE S (Graded S σ) e₁) → Option (FreeE S (Graded S τ) (e₁ ∙ e₂)) :=
  Option.map (· >>= fun M' => .leaf (k M'))

def cong₁ {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} (k : ∀ {κ₁ κ₂} {e' : κ₁ ⇝ κ₂}, S ⨟ • ⊢ σ ! e' → S ⨟ • ⊢ τ ! e') :
    Option (FreeE S (Graded S σ) e) → Option (FreeE S (Graded S τ) e) :=
  Option.map (·.bind₁ fun M' => .leaf (k M'))

def congArg {κ κ₃ κ₄ : 𝔼} {e : κ₃ ⇝ κ₄} {e₂ : κ ⇝ κ₃} (V : Val S • (τ ⇒[e] σ)) :
    Option (FreeE S (Graded S τ) e₂) → Option (FreeE S (Graded S σ) ((1 : κ ⇝ κ) ∙ (e₂ ∙ e))) :=
  Option.map fun t => (t >>= fun N' => (FreeE.leaf (app V N')).cast unitL).cast unitL.symm

def perform (o : O) (n : Nat) : FreeE S (Graded S nat) (S.gr o) := (FreeE.node o n (.leaf ∘ lit)).cast unitR

mutual

def step {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : S ⨟ • ⊢ τ ! e → Option (FreeE S (Graded S τ) e)
  | lit _     => none
  | lam _     => none
  | fix _     => none
  | coe p M   => .coerce p <$> step M
  | succ M    => stepSucc M
  | pred M    => stepPred M
  | ifz M N P => stepIfz M N P
  | op o M    => stepOp (perform o) (op o) M
  | app M N   => stepApp M N
termination_by M => (sizeOf M, 2)

def stepSucc {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : S ⨟ • ⊢ nat ! e → Option (FreeE S (Graded S nat) e)
  | lit n   => some (.leaf (lit (n + 1)))
  | coe p M => .coerce p <$> stepSucc M
  | M       => cong₁ succ (step M)
termination_by M => (sizeOf M, 3)

def stepPred {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : S ⨟ • ⊢ nat ! e → Option (FreeE S (Graded S nat) e)
  | lit n   => some (.leaf (lit (n - 1)))
  | coe p M => .coerce p <$> stepPred M
  | M       => cong₁ pred (step M)
termination_by M => (sizeOf M, 3)

def stepIfz {κ₁ κ₂ κ₃ : 𝔼} {e₁ : κ₁ ⇝ κ₂} {e₂ : κ₂ ⇝ κ₃} :
    S ⨟ • ⊢ nat ! e₁ → S ⨟ • ⊢ τ ! e₂ → S ⨟ • ⊢ τ ! e₂ → Option (FreeE S (Graded S τ) (e₁ ∙ e₂))
  | lit 0,       N, _ => some ((FreeE.leaf N).cast unitL.symm)
  | lit (_ + 1), _, P => some ((FreeE.leaf P).cast unitL.symm)
  | coe p M,     N, P => .coerce (monoR p) <$> stepIfz M N P
  | M,           N, P => cong (ifz · N P) (step M)
termination_by M => (sizeOf M, 3)

def stepOp {κ₁ κ₂ κ₃ : 𝔼} {e : κ₁ ⇝ κ₂} {g : κ₂ ⇝ κ₃} :
    (perform : Nat → FreeE S (Graded S nat) g) → (F : ∀ {κ} {e : κ ⇝ κ₂}, S ⨟ • ⊢ nat ! e → S ⨟ • ⊢ nat ! e ∙ g) →
    S ⨟ • ⊢ nat ! e → Option (FreeE S (Graded S nat) (e ∙ g))
  | perform, _, lit n   => some ((perform n).cast unitL.symm)
  | perform, F, coe p M => .coerce (monoR p) <$> stepOp perform F M
  | _,       F, M       => cong F (step M)
termination_by _ _ M => (sizeOf M, 3)

def stepApp {κ₁ κ₂ κ₃ κ₄ : 𝔼} {e₁ : κ₁ ⇝ κ₂} {e₂ : κ₂ ⇝ κ₃} {e : κ₃ ⇝ κ₄} :
    S ⨟ • ⊢ (τ ⇒[e] σ) ! e₁ → S ⨟ • ⊢ τ ! e₂ → Option (FreeE S (Graded S σ) (e₁ ∙ (e₂ ∙ e)))
  | lam M,   N => stepArg (fun V => M[@V]) (lam M) N
  | fix M,   N => stepArg (fun V => M.subst₂ (fix M) V) (fix M) N
  | coe p M, N => .coerce (monoR p) <$> stepApp M N
  | M,       N => cong (app · N) (step M)
termination_by M N => (sizeOf (app M N), 1)

def stepArg {κ κ₃ κ₄ : 𝔼} {e : κ₃ ⇝ κ₄} {e₂ : κ ⇝ κ₃} :
    (β : Val S • τ → S ⨟ • ⊢ σ ! e) → (V : Val S • (τ ⇒[e] σ)) →
    S ⨟ • ⊢ τ ! e₂ → Option (FreeE S (Graded S σ) ((1 : κ ⇝ κ) ∙ (e₂ ∙ e)))
  | β, _, lit n   => some ((FreeE.leaf (β (lit n))).cast (by rw [unitL, unitL]))
  | β, _, lam M   => some ((FreeE.leaf (β (lam M))).cast (by rw [unitL, unitL]))
  | β, _, fix M   => some ((FreeE.leaf (β (fix M))).cast (by rw [unitL, unitL]))
  | β, V, coe p N => .coerce (monoL (monoR p)) <$> stepArg β V N
  | _, V, N       => congArg V (step N)
termination_by _ _ N => (sizeOf N, 3)

end

def Tm.Value {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : S ⨟ Γ ⊢ τ ! e → Prop
  | lit _ | lam _ | fix _ => True
  | coe _ M => M.Value
  | var _ | succ _ | pred _ | ifz .. | app .. | op .. => False

theorem Tm.Value.mayStop {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : (V : S ⨟ Γ ⊢ τ ! e) → V.Value → MayStop e
  | lit _, _ | lam _, _ | fix _, _ => .intro le_refl
  | coe p V, h => by cases Tm.Value.mayStop V h with | intro h1 => exact .intro (le_trans h1 p)

theorem progress {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} (M : S ⨟ • ⊢ τ ! e) : step M = none ↔ M.Value := by
  induction τ, κ₂, e, M using step.induct
    (motive2 := fun τ σ κ₂ κ₃ κ₄ e₁ e₂ e M N => stepApp M N ≠ none)
    (motive3 := fun τ σ κ₃ κ₄ e e₂ β V N => stepArg β V N ≠ none)
    (motive4 := fun κ₂ κ₃ e g perform F M => stepOp perform F M ≠ none)
    (motive5 := fun τ κ₂ κ₃ e₁ e₂ M N P => stepIfz M N P ≠ none)
    (motive6 := fun κ₂ e M => stepPred M ≠ none)
    (motive7 := fun κ₂ e M => stepSucc M ≠ none) <;>
  intros <;>
  first
    | ((first | cases ‹S ⨟ • ⊢ .nat ! _› | cases ‹S ⨟ • ⊢ (_ ⇒[_] _) ! _› | cases ‹S ⨟ • ⊢ _ ! _›) <;>
        (try exact nomatch ‹• ∋ _›) <;> (try cases ‹Nat›) <;>
        first
          | (exfalso; solve_by_elim (maxDepth := 12) [HEq.rfl])
          | ((first
                | rw [stepSucc.eq_def] | rw [stepPred.eq_def] | rw [stepIfz.eq_def] | rw [stepOp.eq_def]
                | rw [stepApp.eq_def] | rw [stepArg.eq_def]) <;>
              simp_all [cong, cong₁, congArg, Tm.Value]))
    | simp_all [step, stepSucc, stepPred, stepIfz, stepOp, stepApp, stepArg, cong, cong₁, congArg, Tm.Value]

def G (S : Sig O 𝔼) (τ : Ty 𝔼) : GradeStep S (Graded S τ) where
  Value   := Tm.Value
  mayStop := Tm.Value.mayStop
  step    := step

instance {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : Run (S ⨟ • ⊢ τ ! e) (FreeE S (Graded S τ) e) := ⟨(G S τ).run⟩

theorem value_or_steps {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} (L : S ⨟ • ⊢ τ ! e) : L.Value ∨ step L ≠ none := by
  cases h : step L
  · exact .inl ((progress L).mp h)
  · exact .inr nofun

theorem type_soundness {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} {w : List O} {L : Leaf (Graded S τ) κ₂} (M : S ⨟ • ⊢ τ ! e)
    (_ : (w, L) ∈ Tr ⌊I^n M⌋) :
    L.L.Value ∨ step L.L ≠ none :=
  value_or_steps L.L

end EPCF
