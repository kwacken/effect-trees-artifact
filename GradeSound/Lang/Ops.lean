-- §7.2: a run of λM performs only the operations that its term mentions
import GradeSound.Lang.MPCF

namespace MPCF

open Tm

variable {O : Type} (p : O → Prop)

def Tm.Ops : O ⨟ Γ ⊢ τ → Prop
  | var _     => True
  | lit _     => True
  | succ M    => M.Ops
  | pred M    => M.Ops
  | ifz M N P => M.Ops ∧ N.Ops ∧ P.Ops
  | lam M     => M.Ops
  | app M N   => M.Ops ∧ N.Ops
  | op o M    => p o ∧ M.Ops
  | ret M     => M.Ops
  | bnd M N   => M.Ops ∧ N.Ops
  | fix M     => M.Ops

variable {p}

theorem Tm.Ops.rename {ρ : Ren Γ Δ} : (M : O ⨟ Δ ⊢ τ) → M.Ops p → (M.rename ρ).Ops p := by
  intro M; induction M generalizing Γ <;> simp_all [Tm.Ops, Tm.rename]

theorem Tm.Ops.lift {σ : Subst (Tm O) Γ Δ} (hσ : ∀ τ (x : Δ ∋ τ), (σ x).Ops p) :
    ∀ τ (x : Δ ▹ σ' ∋ τ), (σ.lift x).Ops p
  | _, .here => trivial
  | _, .there x => Tm.Ops.rename _ (hσ _ x)

theorem Tm.Ops.subst {σ : Subst (Tm O) Γ Δ} (hσ : ∀ τ (x : Δ ∋ τ), (σ x).Ops p) (M : O ⨟ Δ ⊢ τ) :
    M.Ops p → (M.subst σ).Ops p := by
  induction M generalizing Γ with
  | var x => exact fun _ => hσ _ x
  | lam M ih | fix M ih => exact ih (Tm.Ops.lift hσ)
  | bnd M N ihM ihN => exact fun ⟨h₁, h₂⟩ => ⟨ihM hσ h₁, ihN (Tm.Ops.lift hσ) h₂⟩
  | _ => simp_all [Tm.Ops, Tm.subst]

theorem Tm.Ops.beta {M : O ⨟ Γ ▹ σ ⊢ τ} {N : O ⨟ Γ ⊢ σ} (hM : M.Ops p) (hN : N.Ops p) : M[N].Ops p :=
  hM.subst (fun _ x => by cases x <;> first | exact hN | trivial) M

variable (p) in
def IOps : (τ : Ty) → τ.I O → Prop
  | .nat,     M => M.Ops p
  | .arr _ _, M => M.Ops p
  | .mon _,   t => Free.All p (·.Ops p) t

theorem IOps_nat (M : O ⨟ • ⊢ .nat) : IOps p .nat M ↔ M.Ops p := .rfl
theorem IOps_arr (M : O ⨟ • ⊢ .arr τ σ) : IOps p (.arr τ σ) M ↔ M.Ops p := .rfl
theorem IOps_mon (t : Free O (O ⨟ • ⊢ .mon τ)) : IOps p (.mon τ) t ↔ Free.All p (·.Ops p) t := .rfl

theorem all_leaf {q : A → Prop} : Free.All p q (.leaf a) ↔ q a := ⟨fun | .leaf h => h, .leaf⟩

theorem IOps_pureI : {τ : Ty} → (M : O ⨟ • ⊢ τ) → (IOps p τ (pureI M) ↔ M.Ops p)
  | .nat, _ | .arr _ _, _ => .rfl
  | .mon _, _ => ⟨fun | .leaf h => h, .leaf⟩

theorem step_ops (M : O ⨟ • ⊢ τ) : M.Ops p → ∀ t, step M = some t → IOps p τ t := by
  induction τ, M using step.induct
    (motive2 := fun τ σ M N => M.Ops p → N.Ops p → ∀ t, stepBnd M N = some t → Free.All p (·.Ops p) t) <;>
  simp_all [step, stepBnd, spure, cong, Tm.Ops, IOps_nat, IOps_arr, IOps_mon, IOps_pureI, all_leaf,
    Tm.Ops.beta, pureI_nat, pureI_arr, pureI_mon]
  all_goals first
    | exact fun h => Tm.Ops.beta h h
    | exact fun h => .node h fun _ => .leaf trivial
    | (subst_vars; exact .leaf (Tm.Ops.beta (by assumption) (by assumption)))
    | (rename_i ih _ hN h
       obtain ⟨t₀, h₀, rfl⟩ := h
       exact Free.All.bind (ih t₀ h₀) fun _ ha => .leaf ⟨ha, hN⟩)

theorem run_ops {M : O ⨟ • ⊢ .mon τ} (h : M.Ops p) : ∀ n, Free.All p (·.Ops p) ((U O τ).run n M)
  | 0 => .leaf h
  | n + 1 => (run_ops h n).bind fun M' h' => by
    show Free.All p _ ((step M').getD (.leaf M'))
    cases hs : step M' with
    | none => exact .leaf h'
    | some t => exact step_ops M' h' t hs

theorem trace_ops {M : O ⨟ • ⊢ .mon τ} (h : M.Ops p) (ht : (w, L) ∈ Tr (I^n M)) : ∀ o ∈ w, p o :=
  ((run_ops h n).trace ht).1

end MPCF
