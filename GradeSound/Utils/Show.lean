-- Printing runs: the tree of operations, with the residual terms at its leaves
import GradeSound.Lang.GPCFErase
import GradeSound.Lang.EPCFErase

open Std (Format)

def Var.idx : Γ ∋ τ → Nat
  | .here => 0
  | .there x => x.idx + 1

def Free.fmt [ToString O] (ans : List Nat) (leaf : A → Format) : Free O A → Format
  | .leaf a => leaf a
  | .node o n k => s!"{o} {n}" ++ .nest 2 (.join (ans.map fun m => .line ++ s!"{m} ↦ " ++ (k m).fmt ans leaf))

def Free.traces (ans : List Nat) : Free O A → List (List (O × Nat) × A)
  | .leaf a => [([], a)]
  | .node o _ k => ans.flatMap fun m => (k m).traces ans |>.map fun (w, a) => ((o, m) :: w, a)

namespace MPCF

open Tm

def Tm.mentions (i : Nat) : O ⨟ Γ ⊢ τ → Bool
  | var x     => x.idx == i
  | lit _     => false
  | succ M | pred M | ret M | op _ M => M.mentions i
  | ifz M N P => M.mentions i || N.mentions i || P.mentions i
  | app M N   => M.mentions i || N.mentions i
  | lam M | fix M => M.mentions (i + 1)
  | bnd M N   => M.mentions i || N.mentions (i + 1)

def Tm.atomic : O ⨟ Γ ⊢ τ → Bool
  | var _ | lit _ => true
  | _ => false

def Tm.open : O ⨟ Γ ⊢ τ → Bool
  | ifz .. | lam _ | fix _ | bnd .. => true
  | _ => false

def Tm.fmt [ToString O] (d : Nat) : O ⨟ Γ ⊢ τ → Format
  | var x     => s!"x{d - 1 - x.idx}"
  | lit n     => s!"{n}"
  | succ M    => "succ " ++ arg M (M.fmt d)
  | pred M    => "pred " ++ arg M (M.fmt d)
  | ifz M N P => "ifz " ++ M.fmt d ++ " then " ++ block N (N.fmt d) ++ " else " ++ block P (P.fmt d)
  | lam M     => s!"λ x{d}. " ++ M.fmt (d + 1)
  | app M N   => block M (M.fmt d) ++ " " ++ arg N (N.fmt d)
  | op o (lit 0) => s!"op {o}"
  | op o M    => s!"op {o} " ++ arg M (M.fmt d)
  | ret M     => "ret " ++ arg M (M.fmt d)
  | bnd M N   =>
    let M' := if M.open then .paren (M.fmt d) else M.fmt d
    (if N.mentions 0 then s!"x{d} ← " ++ M' else M') ++ "; " ++ N.fmt (d + 1)
  | fix M     => s!"fix x{d}. " ++ M.fmt (d + 1)
where
  arg {σ} (M : O ⨟ Γ ⊢ σ) (f : Format) : Format := if M.atomic then f else .paren f
  block {σ} (M : O ⨟ Γ ⊢ σ) (f : Format) : Format := if M.open then .paren f else f

end MPCF

namespace GPCF

open MPCF

variable {𝔼 : Type} [TPoMonoid 𝔼] {O : Type} [ToString O] {S : Sig O 𝔼} {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂}

def tree (n : Nat) (ans : List Nat) (M : S ⨟ • ⊢ .mon e τ) : Format :=
  (I^n ⌊M⌋).fmt ans (·.fmt 0)

def traces (n : Nat) (ans : List Nat) (M : S ⨟ • ⊢ .mon e τ) : List (List (O × Nat) × Format) :=
  (I^n ⌊M⌋).traces ans |>.map fun (w, L) => (w, L.fmt 0)

end GPCF

namespace VPCF

open Tm

def Tm.mentions (i : Nat) : O ⨟ Γ ⊢ τ → Bool
  | var x     => x.idx == i
  | lit _     => false
  | succ M | pred M | op _ M => M.mentions i
  | ifz M N P => M.mentions i || N.mentions i || P.mentions i
  | app M N   => M.mentions i || N.mentions i
  | lam M     => M.mentions (i + 1)
  | fix M     => M.mentions (i + 2)

def Tm.atomic : O ⨟ Γ ⊢ τ → Bool
  | var _ | lit _ => true
  | _ => false

def Tm.open : O ⨟ Γ ⊢ τ → Bool
  | ifz .. | lam _ | fix _ | app (lam _) _ => true
  | _ => false

def Tm.fmt [ToString O] (d : Nat) : O ⨟ Γ ⊢ τ → Format
  | var x     => s!"x{d - 1 - x.idx}"
  | lit n     => s!"{n}"
  | succ M    => "succ " ++ arg M (M.fmt d)
  | pred M    => "pred " ++ arg M (M.fmt d)
  | ifz M N P => "ifz " ++ M.fmt d ++ " then " ++ block N (N.fmt d) ++ " else " ++ block P (P.fmt d)
  | app (lam N) M =>
    let M' := if M.open then .paren (M.fmt d) else M.fmt d
    (if N.mentions 0 then s!"x{d} ← " ++ M' else M') ++ "; " ++ N.fmt (d + 1)
  | lam M     => s!"λ x{d}. " ++ M.fmt (d + 1)
  | app M N   => block M (M.fmt d) ++ " " ++ arg N (N.fmt d)
  | op o (lit 0) => s!"op {o}"
  | op o M    => s!"op {o} " ++ arg M (M.fmt d)
  | fix M     => s!"fix x{d} x{d + 1}. " ++ M.fmt (d + 2)
where
  arg {σ} (M : O ⨟ Γ ⊢ σ) (f : Format) : Format := if M.atomic then f else .paren f
  block {σ} (M : O ⨟ Γ ⊢ σ) (f : Format) : Format := if M.open then .paren f else f

end VPCF

namespace EPCF

open VPCF

variable {𝔼 : Type} [TPoMonoid 𝔼] {O : Type} [ToString O] {S : Sig O 𝔼} {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂}

def tree (n : Nat) (ans : List Nat) (M : S ⨟ • ⊢ τ ! e) : Format :=
  (I^n ⌊M⌋).fmt ans (·.fmt 0)

def traces (n : Nat) (ans : List Nat) (M : S ⨟ • ⊢ τ ! e) : List (List (O × Nat) × Format) :=
  (I^n ⌊M⌋).traces ans |>.map fun (w, L) => (w, L.fmt 0)

end EPCF
