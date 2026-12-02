-- §6: soundness for ungraded terms, erasing λG to λM
import GradeSound.Refine
import GradeSound.Lang.MPCF
import GradeSound.Lang.GPCF

namespace GPCF

open TPoMonoid MPCF

variable {𝔼 : Type} [TPoMonoid 𝔼] {S : Sig O 𝔼}

---------------------------------------- Erasure ----------------------------------------

@[reducible] def Ty.erase : Ty 𝔼 → MPCF.Ty
  | .nat     => .nat
  | .arr τ σ => .arr τ.erase σ.erase
  | .mon _ τ => .mon τ.erase

scoped notation "⌊" τ "⌋" => GPCF.Ty.erase τ
scoped notation "⌊" Γ "⌋" => Ctx.map GPCF.Ty.erase Γ

def Tm.erase : S ⨟ Γ ⊢ τ → O ⨟ ⌊Γ⌋ ⊢ ⌊τ⌋
  | .var x     => .var (x.map Ty.erase)
  | .lit n     => .lit n
  | .succ M    => .succ M.erase
  | .pred M    => .pred M.erase
  | .ifz M N P => .ifz M.erase N.erase P.erase
  | .lam M     => .lam M.erase
  | .app M N   => .app M.erase N.erase
  | .op o M    => .op o M.erase
  | .ret M     => .ret M.erase
  | .bnd M N   => .bnd M.erase N.erase
  | .fix M     => .fix M.erase
  | .coe _ M   => M.erase

scoped notation "⌊" M "⌋" => GPCF.Tm.erase M

theorem erase_rename {ρ : Ren Γ Δ} {ρ'} (h : Ren.Sim Ty.erase ρ ρ') :
    (M : S ⨟ Δ ⊢ τ) → ⌊M.rename ρ⌋ = ⌊M⌋.rename ρ'
  | .var x     => congrArg MPCF.Tm.var (h x)
  | .lit _     => rfl
  | .succ M    => congrArg MPCF.Tm.succ (erase_rename h M)
  | .pred M    => congrArg MPCF.Tm.pred (erase_rename h M)
  | .ifz M N P => congrArg₃ MPCF.Tm.ifz (erase_rename h M) (erase_rename h N) (erase_rename h P)
  | .lam M     => congrArg MPCF.Tm.lam (erase_rename h.lift M)
  | .app M N   => congrArg₂ MPCF.Tm.app (erase_rename h M) (erase_rename h N)
  | .op o M    => congrArg (MPCF.Tm.op o) (erase_rename h M)
  | .ret M     => congrArg MPCF.Tm.ret (erase_rename h M)
  | .bnd M N   => congrArg₂ MPCF.Tm.bnd (erase_rename h M) (erase_rename h.lift N)
  | .fix M     => congrArg MPCF.Tm.fix (erase_rename h.lift M)
  | .coe _ M   => erase_rename h M

def E : Sim Ty.erase (Tm S) (MPCF.Tm O) where
  R M M'    := ⌊M⌋ = M'
  var _     := rfl
  rename    := fun h hρ => h ▸ erase_rename hρ _

theorem erase_subst {σ : Subst (Tm S) Γ Δ} {σ'} (h : E.Subst σ σ') :
    (M : S ⨟ Δ ⊢ τ) → ⌊M.subst σ⌋ = ⌊M⌋.subst σ'
  | .var x     => h x
  | .lit _     => rfl
  | .succ M    => congrArg MPCF.Tm.succ (erase_subst h M)
  | .pred M    => congrArg MPCF.Tm.pred (erase_subst h M)
  | .ifz M N P => congrArg₃ MPCF.Tm.ifz (erase_subst h M) (erase_subst h N) (erase_subst h P)
  | .lam M     => congrArg MPCF.Tm.lam (erase_subst (E.lift h) M)
  | .app M N   => congrArg₂ MPCF.Tm.app (erase_subst h M) (erase_subst h N)
  | .op o M    => congrArg (MPCF.Tm.op o) (erase_subst h M)
  | .ret M     => congrArg MPCF.Tm.ret (erase_subst h M)
  | .bnd M N   => congrArg₂ MPCF.Tm.bnd (erase_subst h M) (erase_subst (E.lift h) N)
  | .fix M     => congrArg MPCF.Tm.fix (erase_subst (E.lift h) M)
  | .coe _ M   => erase_subst h M

theorem erase_beta (M : S ⨟ Γ ▹ σ ⊢ τ) (N : S ⨟ Γ ⊢ σ) : ⌊M[N]⌋ = ⌊M⌋[⌊N⌋] :=
  erase_subst (E.ext E.id rfl) M

def eraseI : {τ : Ty 𝔼} → τ.I S → (⌊τ⌋).I O
  | .nat,     M => ⌊M⌋
  | .arr _ _, M => ⌊M⌋
  | .mon _ _, t => t.erase Tm.erase

theorem eraseI_pureI : {τ : Ty 𝔼} → (M : S ⨟ • ⊢ τ) → eraseI (pureI M) = MPCF.pureI ⌊M⌋
  | .nat,     _ => rfl
  | .arr _ _, _ => rfl
  | .mon _ _, _ => rfl

theorem eraseI_mon {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} (t : FreeE S (Graded S τ) e) :
    eraseI (τ := .mon e τ) t = (t.erase Tm.erase : Free O (O ⨟ • ⊢ .mon ⌊τ⌋)) := rfl

theorem eraseI_nat (M : S ⨟ • ⊢ .nat) : eraseI (τ := .nat) M = ⌊M⌋ := rfl

theorem eraseI_arr (M : S ⨟ • ⊢ τ ⇒ σ) : eraseI (τ := τ ⇒ σ) M = ⌊M⌋ := rfl

theorem eraseI_bind {κ₁ κ₂ κ₃ : 𝔼} {e₁ : κ₁ ⇝ κ₂} {e₂ : κ₂ ⇝ κ₃} (N : S ⨟ • ▹ τ ⊢ .mon e₂ σ) :
    eraseI (τ := .mon (e₁ ∙ e₂) σ) ∘ (FreeE.bind · fun M' => .leaf (Tm.bnd M' N)) =
    (· >>= fun M' => Free.leaf (MPCF.Tm.bnd M' ⌊N⌋)) ∘ eraseI (τ := .mon e₁ τ) :=
  funext (FreeE.erase_bind fun _ => rfl)

attribute [local simp] Tm.erase erase_beta eraseI_pureI eraseI_nat eraseI_arr eraseI_mon pureI_nat pureI_arr
  pureI_mon MPCF.pureI_nat MPCF.pureI_arr MPCF.pureI_mon FreeE.erase FreeE.erase_cast Function.comp_def

theorem erase_step (M : S ⨟ • ⊢ τ) : MPCF.step ⌊M⌋ = eraseI <$> step M := by
  induction τ, M using step.induct
    (motive2 := fun τ σ κ₁ κ₂ κ₃ e₁ e₂ M N =>
      MPCF.stepBnd ⌊M⌋ ⌊N⌋ = eraseI (τ := .mon (e₁ ∙ e₂) σ) <$> stepBnd M N) <;>
  simp_all [step, stepBnd, MPCF.step, MPCF.stepBnd, spure, MPCF.spure, cong, MPCF.cong] <;>
  first
    | rfl
    | (cases ‹S ⨟ • ⊢ .nat›   <;> (try exact nomatch ‹• ∋ _›) <;> simp_all [MPCF.step, MPCF.cong]; done)
    | (cases ‹S ⨟ • ⊢ _ ⇒ _›  <;> (try exact nomatch ‹• ∋ _›) <;> simp_all [MPCF.step, MPCF.cong]; done)
    | (cases ‹S ⨟ • ⊢ .mon _ _› <;> (try exact nomatch ‹• ∋ _›) <;> simp_all [MPCF.stepBnd] <;>
        first
          | exact congrArg (Option.map · _) (eraseI_bind _).symm
          | solve_by_elim [HEq.rfl])

theorem erase_value (M : S ⨟ Γ ⊢ τ) : ⌊M⌋.Value → M.Value := by
  induction M <;> simp_all [Tm.erase, MPCF.Tm.Value, Tm.Value]

abbrev Er (S : Sig O 𝔼) (τ : Ty 𝔼) : Erasure (G S τ) (U O ⌊τ⌋) where
  erase       := fun M => ⌊M⌋
  step_erase  := fun M => (erase_step M).symm
  value_erase := erase_value

local notation:50 "gr " w:max " ∙ " e':max " ≤ " e:51 => Sig.GrSeqLe S w e' e
local notation:50 "gr " w:max " ≤ " e:51 => Sig.GrLe S w e

theorem grade_soundness {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} {w : List O} {L : O ⨟ • ⊢ .mon ⌊τ⌋}
    (M : S ⨟ • ⊢ .mon e τ) (h : (w, L) ∈ Tr (I^n ⌊M⌋)) :
    (∃ L', (w, L') ∈ Tr ⌊I^n M⌋ ∧ ⌊L'.L⌋ = L ∧ gr w ∙ L'.e ≤ e ∧ (L.Value → L'.input = κ₂)) ∧
      (L.Value → gr w ≤ e) := by
  obtain ⟨⟨L', hL', hE, hle⟩, hv⟩ := (Er S τ).grade_soundness M h
  refine ⟨⟨L', hL', hE, hle, fun hL => ?_⟩, hv⟩
  subst hE
  exact (Tm.Value.mayStop L'.L (erase_value L'.L hL)).input_eq

theorem transfer {𝕋 : GrType 𝔼 → GrType 𝔼} [∀ P, _root_.Graded (𝕋 P)] [OpMonad S 𝕋]
    {T : Type → Type} [Monad T] {run : O → Nat → T Nat} (R : Refines S 𝕋 T run)
    {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} (M : S ⨟ • ⊢ .mon e τ) (n : Nat) :
    (I^n ⌊M⌋).init run = R.U Tm.erase (I^n M).init :=
  R.transfer (Er S τ) M n

end GPCF