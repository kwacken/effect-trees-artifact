-- App. C: effect soundness, erasing λE to λV
import GradeSound.Lang.VPCF
import GradeSound.Lang.EPCF

namespace EPCF

open TPoMonoid VPCF

variable {𝔼 : Type} [TPoMonoid 𝔼] {O : Type} {S : Sig O 𝔼}

---------------------------------------- Erasure ----------------------------------------

@[reducible] def Ty.erase : Ty 𝔼 → VPCF.Ty
  | .nat       => .nat
  | .arr τ _ σ => .arr τ.erase σ.erase

scoped notation "⌊" τ "⌋" => EPCF.Ty.erase τ
scoped notation "⌊" Γ "⌋" => Ctx.map EPCF.Ty.erase Γ

def Tm.erase {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} : S ⨟ Γ ⊢ τ ! e → O ⨟ ⌊Γ⌋ ⊢ ⌊τ⌋
  | .var x     => .var (x.map Ty.erase)
  | .lit n     => .lit n
  | .succ M    => .succ M.erase
  | .pred M    => .pred M.erase
  | .ifz M N P => .ifz M.erase N.erase P.erase
  | .lam M     => .lam M.erase
  | .app M N   => .app M.erase N.erase
  | .op o M    => .op o M.erase
  | .fix M     => .fix M.erase
  | .coe _ M   => M.erase

scoped notation "⌊" M "⌋" => EPCF.Tm.erase M

theorem erase_rename {ρ : Ren Γ Δ} {ρ'} (h : Ren.Sim Ty.erase ρ ρ') {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} :
    (M : S ⨟ Δ ⊢ τ ! e) → ⌊M.rename ρ⌋ = ⌊M⌋.rename ρ'
  | .var x     => congrArg VPCF.Tm.var (h x)
  | .lit _     => rfl
  | .succ M    => congrArg VPCF.Tm.succ (erase_rename h M)
  | .pred M    => congrArg VPCF.Tm.pred (erase_rename h M)
  | .ifz M N P => congrArg₃ VPCF.Tm.ifz (erase_rename h M) (erase_rename h N) (erase_rename h P)
  | .lam M     => congrArg VPCF.Tm.lam (erase_rename h.lift M)
  | .app M N   => congrArg₂ VPCF.Tm.app (erase_rename h M) (erase_rename h N)
  | .op o M    => congrArg (VPCF.Tm.op o) (erase_rename h M)
  | .fix M     => congrArg VPCF.Tm.fix (erase_rename h.lift.lift M)
  | .coe _ M   => erase_rename h M

def E : Sim Ty.erase (Val S) (VPCF.Tm O) where
  R V M'    := ∀ κ, ⌊V (κ := κ)⌋ = M'
  var _ _   := rfl
  rename    := fun h hρ κ => (h κ) ▸ erase_rename hρ _

theorem erase_subst {σ : Subst (Val S) Γ Δ} {σ'} (h : E.Subst σ σ') {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} :
    (M : S ⨟ Δ ⊢ τ ! e) → ⌊M.subst σ⌋ = ⌊M⌋.subst σ'
  | .var x     => h x _
  | .lit _     => rfl
  | .succ M    => congrArg VPCF.Tm.succ (erase_subst h M)
  | .pred M    => congrArg VPCF.Tm.pred (erase_subst h M)
  | .ifz M N P => congrArg₃ VPCF.Tm.ifz (erase_subst h M) (erase_subst h N) (erase_subst h P)
  | .lam M     => congrArg VPCF.Tm.lam (erase_subst (E.lift h) M)
  | .app M N   => congrArg₂ VPCF.Tm.app (erase_subst h M) (erase_subst h N)
  | .op o M    => congrArg (VPCF.Tm.op o) (erase_subst h M)
  | .fix M     => congrArg VPCF.Tm.fix (erase_subst (E.lift (E.lift h)) M)
  | .coe _ M   => erase_subst h M

theorem erase_beta {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} (M : S ⨟ Γ ▹ τ ⊢ σ ! e) {V : Val S Γ τ} {V'}
    (hV : ∀ κ, ⌊V (κ := κ)⌋ = V') : ⌊M[@V]⌋ = ⌊M⌋[V'] :=
  erase_subst (E.ext E.id hV) M

theorem erase_subst₂ {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} (M : S ⨟ Γ ▹ τ₁ ▹ τ₂ ⊢ σ ! e) {F : Val S Γ τ₁} {V : Val S Γ τ₂}
    {F' V'} (hF : ∀ κ, ⌊F (κ := κ)⌋ = F') (hV : ∀ κ, ⌊V (κ := κ)⌋ = V') :
    ⌊M.subst₂ @F @V⌋ = ⌊M⌋.subst₂ F' V' :=
  erase_subst (E.ext (E.ext E.id hF) hV) M

---------------------------------------- Step ----------------------------------------

abbrev eraseI {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} (t : FreeE S (Graded S τ) e) : Free O (O ⨟ • ⊢ ⌊τ⌋) :=
  t.erase Tm.erase

theorem eraseI_cong {κ₁ κ₂ κ₃ : 𝔼} {e₁ : κ₁ ⇝ κ₂} {e₂ : κ₂ ⇝ κ₃}
    {k : ∀ {κ} {e' : κ ⇝ κ₂}, S ⨟ • ⊢ σ ! e' → S ⨟ • ⊢ τ ! e' ∙ e₂} {k' : O ⨟ • ⊢ ⌊σ⌋ → O ⨟ • ⊢ ⌊τ⌋}
    (h : ∀ {κ} {e' : κ ⇝ κ₂} (M : S ⨟ • ⊢ σ ! e'), ⌊k M⌋ = k' ⌊M⌋) (t : Option (FreeE S (Graded S σ) e₁)) :
    eraseI <$> cong k t = VPCF.cong k' (eraseI <$> t) := by
  cases t with
  | none => rfl
  | some t =>
    refine congrArg some (FreeE.erase_bind (fun M => ?_) t)
    exact congrArg Free.leaf (h M)

theorem eraseI_cong₁ {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂}
    {k : ∀ {κ₁ κ₂} {e' : κ₁ ⇝ κ₂}, S ⨟ • ⊢ σ ! e' → S ⨟ • ⊢ τ ! e'} {k' : O ⨟ • ⊢ ⌊σ⌋ → O ⨟ • ⊢ ⌊τ⌋}
    (h : ∀ {κ₁ κ₂} {e' : κ₁ ⇝ κ₂} (M : S ⨟ • ⊢ σ ! e'), ⌊k M⌋ = k' ⌊M⌋) (t : Option (FreeE S (Graded S σ) e)) :
    eraseI <$> cong₁ k t = VPCF.cong k' (eraseI <$> t) := by
  cases t with
  | none => rfl
  | some t =>
    refine congrArg some (FreeE.erase_bind₁ (fun M => ?_) t)
    exact congrArg Free.leaf (h M)

theorem eraseI_congArg {κ κ₃ κ₄ : 𝔼} {e : κ₃ ⇝ κ₄} {e₂ : κ ⇝ κ₃} {V : Val S • (τ ⇒[e] σ)} {V'} (hV : E.R @V V')
    (t : Option (FreeE S (Graded S τ) e₂)) : eraseI <$> congArg V t = VPCF.cong (.app V' ·) (eraseI <$> t) := by
  cases t with
  | none => rfl
  | some t =>
    refine congrArg some ((FreeE.erase_cast _ _).trans (FreeE.erase_bind (fun N' => ?_) t))
    exact (FreeE.erase_cast _ _).trans (congrArg (fun V' => Free.leaf (VPCF.Tm.app V' ⌊N'⌋)) (hV _))

attribute [local simp] Tm.erase FreeE.erase FreeE.erase_cast Function.comp_def

theorem erase_step {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} (M : S ⨟ • ⊢ τ ! e) : VPCF.step ⌊M⌋ = eraseI <$> step M := by
  induction τ, κ₂, e, M using step.induct
    (motive2 := fun τ σ κ₂ κ₃ κ₄ e₁ e₂ e M N => VPCF.stepApp ⌊M⌋ ⌊N⌋ = eraseI <$> stepApp M N)
    (motive3 := fun τ σ κ₃ κ₄ e e₂ β V N =>
      ∀ {β' V'}, (∀ {W : Val S • τ} {W'}, E.R @W W' → ⌊β @W⌋ = β' W') → E.R @V V' →
        VPCF.stepArg β' V' ⌊N⌋ = eraseI <$> stepArg β V N)
    (motive4 := fun κ₂ κ₃ e g perform F M =>
      ∀ {perform' F'}, (∀ n, eraseI (perform n) = perform' n) →
        (∀ {κ} {e : κ ⇝ κ₂} (M : S ⨟ • ⊢ .nat ! e), ⌊F M⌋ = F' ⌊M⌋) →
        VPCF.stepOp perform' F' ⌊M⌋ = eraseI <$> stepOp perform F M)
    (motive5 := fun τ κ₂ κ₃ e₁ e₂ M N P => VPCF.stepIfz ⌊M⌋ ⌊N⌋ ⌊P⌋ = eraseI <$> stepIfz M N P)
    (motive6 := fun κ₂ e M => VPCF.stepPred ⌊M⌋ = eraseI <$> stepPred M)
    (motive7 := fun κ₂ e M => VPCF.stepSucc ⌊M⌋ = eraseI <$> stepSucc M) <;>
  intros <;>
  first
    | ((first | cases ‹S ⨟ • ⊢ .nat ! _› | cases ‹S ⨟ • ⊢ (_ ⇒[_] _) ! _› | cases ‹S ⨟ • ⊢ _ ! _›) <;>
        (try exact nomatch ‹• ∋ _›) <;> (try cases ‹Nat›) <;>
        first
          | (exfalso; solve_by_elim (maxDepth := 12) [HEq.rfl])
          | ((first
                | rw [stepSucc.eq_def, VPCF.stepSucc.eq_def] | rw [stepPred.eq_def, VPCF.stepPred.eq_def]
                | rw [stepIfz.eq_def, VPCF.stepIfz.eq_def] | rw [stepOp.eq_def, VPCF.stepOp.eq_def]
                | rw [stepApp.eq_def, VPCF.stepApp.eq_def] | rw [stepArg.eq_def, VPCF.stepArg.eq_def]) <;>
              simp only [Tm.erase] at * <;> rw [‹VPCF.step _ = _›] <;>
              first
                | (refine Eq.symm (eraseI_cong ?_ _); intros; first | rfl | apply_assumption)
                | (refine Eq.symm (eraseI_cong₁ ?_ _); intros; rfl)
                | (refine Eq.symm (eraseI_congArg ?_ _); assumption)))
    | (simp_all [step, stepSucc, stepPred, stepIfz, stepOp, stepApp, stepArg, VPCF.step, VPCF.stepSucc,
          VPCF.stepPred, VPCF.stepIfz, VPCF.stepOp, VPCF.stepApp, VPCF.stepArg, VPCF.spure, perform] <;>
        first
          | (apply_assumption <;>
              first
                | assumption
                | exact fun _ => rfl
                | (intros
                   first | rfl | (apply erase_beta; assumption) | (apply erase_subst₂ _ (fun _ => rfl); assumption)))
          | (symm; apply_assumption; intro; rfl))

theorem erase_value {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} (M : S ⨟ Γ ⊢ τ ! e) : ⌊M⌋.Value → M.Value := by
  induction M <;> simp_all [VPCF.Tm.Value, Tm.Value]

abbrev Er (S : Sig O 𝔼) (τ : Ty 𝔼) : Erasure (G S τ) (U O ⌊τ⌋) where
  erase       := fun M => ⌊M⌋
  step_erase  := fun M => (erase_step M).symm
  value_erase := erase_value

local notation:50 "gr " w:max " ∙ " e':max " ≤ " e:51 => Sig.GrSeqLe S w e' e
local notation:50 "gr " w:max " ≤ " e:51 => Sig.GrLe S w e

theorem effect_soundness {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} {w : List O} {L : O ⨟ • ⊢ ⌊τ⌋}
    (M : S ⨟ • ⊢ τ ! e) (h : (w, L) ∈ Tr (I^n ⌊M⌋)) :
    (∃ L', (w, L') ∈ Tr ⌊I^n M⌋ ∧ ⌊L'.L⌋ = L ∧ gr w ∙ L'.e ≤ e) ∧ (L.Value → gr w ≤ e) :=
  (Er S τ).grade_soundness M h

end EPCF
