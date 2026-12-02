-- Nameful syntax for λG and λE, with coercions discharged by `grade`
import GradeSound.Utils.Solver
import GradeSound.Lang.GPCF
import GradeSound.Lang.EPCF

open TPoMonoid TKA

---------------------------------------- Surface syntax ----------------------------------------

namespace GPCF

variable {𝔼 : Type} [TKA 𝔼] {S : Sig O 𝔼} {κ₁ κ₂ : 𝔼}

instance : Coe Nat (S ⨟ Γ ⊢ .nat) := ⟨Tm.lit⟩

def Tm.ifzJ {e₁ e₂ : κ₁ ⇝ κ₂} (M : S ⨟ Γ ⊢ .nat) (N : S ⨟ Γ ⊢ .mon e₁ τ) (P : S ⨟ Γ ⊢ .mon e₂ τ) :
    S ⨟ Γ ⊢ .mon (e₁ + e₂) τ :=
  .ifz M (.coe le_union_left N) (.coe le_union_right P)

declare_syntax_cat gpcf (behavior := symbol)

syntax:max ident : gpcf
syntax:max num : gpcf
syntax:max "(" gpcf ")" : gpcf
syntax:max "!" term:max : gpcf
syntax:arg "succ " gpcf:max : gpcf
syntax:arg "pred " gpcf:max : gpcf
syntax:arg "ret " gpcf:max : gpcf
syntax:arg "op " term:max (ppSpace gpcf:max)? : gpcf
syntax:arg "coe " gpcf:max : gpcf
syntax:arg "coe" "[" term "] " gpcf:max : gpcf
syntax:arg gpcf:arg ppSpace gpcf:max : gpcf
syntax:10 "ifz " gpcf " then " gpcf " else " gpcf : gpcf
syntax:10 "λ " ident ". " gpcf : gpcf
syntax:10 "fix " ident ". " gpcf : gpcf
syntax:10 "fix " "(" ident " : " term ")" ". " gpcf : gpcf
syntax:10 ident " ← " gpcf:11 "; " gpcf : gpcf
syntax:10 gpcf:11 "; " gpcf : gpcf

open Lean

def _root_.varOf : Nat → MacroM Term
  | 0 => `(Var.here)
  | n + 1 => do `(Var.there $(← varOf n))

partial def monadic : TSyntax `gpcf → Bool
  | `(gpcf| ($M:gpcf)) => monadic M
  | `(gpcf| ret $_) | `(gpcf| op $_ $[$_]?) | `(gpcf| coe $_) | `(gpcf| coe[$_] $_)
  | `(gpcf| fix ($_ : $_). $_) | `(gpcf| $_:ident ← $_; $_) | `(gpcf| $_; $_) => true
  | `(gpcf| ifz $_ then $N else $P) => monadic N || monadic P
  | _ => false

mutual

partial def synth (Γ : List Name) : TSyntax `gpcf → MacroM Term
  | `(gpcf| $x:ident) =>
    match Γ.idxOf? x.getId with
    | some n => do `(Tm.var $(← varOf n))
    | none => if Γ.isEmpty then pure x else `(Tm.rename $x Ren.empty)
  | `(gpcf| $n:num) => `(Tm.lit $n)
  | `(gpcf| ($M:gpcf)) => synth Γ M
  | `(gpcf| !$t) => pure t
  | `(gpcf| succ $M) => do `(Tm.succ $(← synth Γ M))
  | `(gpcf| pred $M) => do `(Tm.pred $(← synth Γ M))
  | `(gpcf| ret $M) => do `(Tm.ret $(← synth Γ M))
  | `(gpcf| op $o) => `(Tm.op $o (Tm.lit 0))
  | `(gpcf| op $o $M) => do `(Tm.op $o $(← synth Γ M))
  | `(gpcf| coe $M) => do `(Tm.coe (by grade) $(← synth Γ M))
  | `(gpcf| coe[$h] $M) => do `(Tm.coe $h $(← synth Γ M))
  | `(gpcf| ifz $M then $N else $P) => do
    if monadic N || monadic P then `(Tm.ifzJ $(← synth Γ M) $(← synth Γ N) $(← synth Γ P))
    else `(Tm.ifz $(← synth Γ M) $(← synth Γ N) $(← synth Γ P))
  | `(gpcf| λ $x. $M) => do `(Tm.lam $(← synth (x.getId :: Γ) M))
  | `(gpcf| fix $r. $M) => do `(Tm.fix $(← check (r.getId :: Γ) M))
  | `(gpcf| fix ($r : $e). $M) => do `(Tm.fix (e := $e) $(← check (r.getId :: Γ) M))
  | `(gpcf| $x:ident ← $M; $N) => do `(Tm.bnd $(← synth Γ M) $(← synth (x.getId :: Γ) N))
  | `(gpcf| $M; $N) => do `(Tm.bnd $(← synth Γ M) $(← synth (Name.anonymous :: Γ) N))
  | `(gpcf| $M $N) => do `(Tm.app $(← synth Γ M) $(← synth Γ N))
  | _ => Macro.throwUnsupported

partial def check (Γ : List Name) : TSyntax `gpcf → MacroM Term
  | `(gpcf| ($M:gpcf)) => check Γ M
  | `(gpcf| λ $x. $M) => do `(Tm.lam $(← check (x.getId :: Γ) M))
  | `(gpcf| ifz $M then $N else $P) => do `(Tm.ifz $(← synth Γ M) $(← check Γ N) $(← check Γ P))
  | `(gpcf| fix $r. $M) => do `(Tm.fix $(← check (r.getId :: Γ) M))
  | M => do if monadic M then `(Tm.coe (by grade) $(← synth Γ M)) else synth Γ M

end

scoped macro "⟪" M:gpcf "⟫" : term => check [] M

end GPCF

namespace EPCF

variable {𝔼 : Type} [TKA 𝔼] {S : Sig O 𝔼}

instance {κ : 𝔼} : Coe Nat (S ⨟ Γ ⊢ .nat ! (1 : κ ⇝ κ)) := ⟨Tm.lit⟩

def Tm.ifzJ {κ₁ κ₂ κ₃ : 𝔼} {e₁ : κ₁ ⇝ κ₂} {e₂ e₃ : κ₂ ⇝ κ₃}
    (M : S ⨟ Γ ⊢ .nat ! e₁) (N : S ⨟ Γ ⊢ τ ! e₂) (P : S ⨟ Γ ⊢ τ ! e₃) : S ⨟ Γ ⊢ τ ! e₁ ∙ (e₂ + e₃) :=
  .ifz M (.coe le_union_left N) (.coe le_union_right P)

declare_syntax_cat epcf (behavior := symbol)

syntax:max ident : epcf
syntax:max num : epcf
syntax:max "(" epcf ")" : epcf
syntax:max "!" term:max : epcf
syntax:arg "succ " epcf:max : epcf
syntax:arg "pred " epcf:max : epcf
syntax:arg "op " term:max (ppSpace epcf:max)? : epcf
syntax:arg "coe " epcf:max : epcf
syntax:arg "coe" "[" term "] " epcf:max : epcf
syntax:arg epcf:arg ppSpace epcf:max : epcf
syntax:10 "ifz " epcf " then " epcf " else " epcf : epcf
syntax:10 "λ " ident ". " epcf : epcf
syntax:10 "fix " ident ppSpace ident ". " epcf : epcf
syntax:10 ident " ← " epcf:11 "; " epcf : epcf
syntax:10 epcf:11 "; " epcf : epcf

open Lean

mutual

partial def synth (Γ : List Name) : TSyntax `epcf → MacroM Term
  | `(epcf| $x:ident) =>
    match Γ.idxOf? x.getId with
    | some n => do `(Tm.var $(← varOf n))
    | none => if Γ.isEmpty then pure x else `(Tm.rename $x Ren.empty)
  | `(epcf| $n:num) => `(Tm.lit $n)
  | `(epcf| ($M:epcf)) => synth Γ M
  | `(epcf| !$t) => pure t
  | `(epcf| succ $M) => do `(Tm.succ $(← synth Γ M))
  | `(epcf| pred $M) => do `(Tm.pred $(← synth Γ M))
  | `(epcf| op $o) => `(Tm.op $o (Tm.lit 0))
  | `(epcf| op $o $M) => do `(Tm.op $o $(← synth Γ M))
  | `(epcf| coe $M) => do `(Tm.coe (by grade) $(← synth Γ M))
  | `(epcf| coe[$h] $M) => do `(Tm.coe $h $(← synth Γ M))
  | `(epcf| ifz $M then $N else $P) => do `(Tm.ifzJ $(← synth Γ M) $(← synth Γ N) $(← synth Γ P))
  | `(epcf| λ $x. $M) => do `(Tm.lam $(← synth (x.getId :: Γ) M))
  | `(epcf| fix $f $x. $M) => do `(Tm.fix $(← check (x.getId :: f.getId :: Γ) M))
  | `(epcf| $x:ident ← $M; $N) => do `(Tm.app (Tm.lam $(← synth (x.getId :: Γ) N)) $(← synth Γ M))
  | `(epcf| $M; $N) => do `(Tm.app (Tm.lam $(← synth (Name.anonymous :: Γ) N)) $(← synth Γ M))
  | `(epcf| $M $N) => do `(Tm.app $(← synth Γ M) $(← synth Γ N))
  | _ => Macro.throwUnsupported

partial def check (Γ : List Name) : TSyntax `epcf → MacroM Term
  | `(epcf| ($M:epcf)) => check Γ M
  | `(epcf| λ $x. $M) => do `(Tm.lam $(← check (x.getId :: Γ) M))
  | `(epcf| fix $f $x. $M) => do `(Tm.fix $(← check (x.getId :: f.getId :: Γ) M))
  | M => do `(Tm.coe (by grade) $(← synth Γ M))

end

scoped macro "⟪" M:epcf "⟫" : term => check [] M

end EPCF
