-- §5.1: intrinsically-typed syntax: contexts, variables, renaming and substitution

inductive Ctx (A : Type) : Type where
  | nil : Ctx A
  | ext : Ctx A → A → Ctx A

notation "•" => Ctx.nil
infixl:67 " ▹ " => Ctx.ext

@[reducible] def Ctx.map (f : A → B) : Ctx A → Ctx B
  | • => •
  | Γ ▹ τ => Ctx.map f Γ ▹ f τ

inductive Var {A : Type} : Ctx A → A → Type where
  | here  {Γ : Ctx A} {τ : A} : Var (Γ ▹ τ) τ
  | there {Γ : Ctx A} {τ σ : A} : Var Γ τ → Var (Γ ▹ σ) τ

infix:50 " ∋ " => Var

def Ren (Γ Δ : Ctx A) : Type := ∀ ⦃τ⦄, Δ ∋ τ → Γ ∋ τ

def Ren.wk : Ren (Γ ▹ σ) Γ := fun _ => .there

def Ren.empty : Ren Γ • := fun _ x => nomatch x

def Ren.lift (ρ : Ren Γ Δ) : Ren (Γ ▹ σ) (Δ ▹ σ)
  | _, .here => .here
  | _, .there x => .there (ρ x)

class Syntax (T : Ctx A → A → Type) where
  var    {Γ : Ctx A} {τ : A} : Γ ∋ τ → T Γ τ
  rename {Γ Δ : Ctx A} {τ : A} : T Δ τ → Ren Γ Δ → T Γ τ

def Subst (T : Ctx A → A → Type) (Γ Δ : Ctx A) : Type := ∀ ⦃τ⦄, Δ ∋ τ → T Γ τ

def Subst.id [Syntax T] : Subst T Γ Γ := fun _ => Syntax.var

def Subst.ext (σ : Subst T Γ Δ) (N : T Γ τ) : Subst T Γ (Δ ▹ τ)
  | _, .here => N
  | _, .there x => σ x

def Subst.lift [Syntax T] (σ : Subst T Γ Δ) : Subst T (Γ ▹ τ) (Δ ▹ τ)
  | _, .here => Syntax.var .here
  | _, .there x => Syntax.rename (σ x) Ren.wk

class Substitute (T : Ctx A → A → Type) extends Syntax T where
  subst {Γ Δ : Ctx A} {τ : A} : T Δ τ → Subst T Γ Δ → T Γ τ

instance [Substitute T] : GetElem (T (Γ ▹ τ) σ) (T Γ τ) (T Γ σ) (fun _ _ => True) where
  getElem M N _ := Substitute.subst M (Subst.id.ext N)

---------------------------------------- Erasure ----------------------------------------

theorem congrArg₂ (f : α → β → γ) {a a' : α} {b b' : β} : a = a' → b = b' → f a b = f a' b'
  | rfl, rfl => rfl

theorem congrArg₃ (f : α → β → γ → δ) {a a' : α} {b b' : β} {c c' : γ} :
    a = a' → b = b' → c = c' → f a b c = f a' b' c'
  | rfl, rfl, rfl => rfl

def Var.map (f : A → B) : Γ ∋ τ → Γ.map f ∋ f τ
  | .here => .here
  | .there x => .there (x.map f)

def Ren.Sim (f : A → B) (ρ : Ren Γ Δ) (ρ' : Ren (Γ.map f) (Δ.map f)) : Prop :=
  ∀ ⦃τ⦄ (x : Δ ∋ τ), (ρ x).map f = ρ' (x.map f)

theorem Ren.Sim.wk : Ren.Sim f (Ren.wk (Γ := Γ) (σ := σ)) Ren.wk := fun _ _ => rfl

theorem Ren.Sim.lift {ρ : Ren Γ Δ} {ρ' : Ren (Γ.map f) (Δ.map f)} (h : Ren.Sim f ρ ρ') :
    Ren.Sim f (ρ.lift (σ := σ)) ρ'.lift
  | _, .here => rfl
  | _, .there x => congrArg Var.there (h x)

structure Sim (f : A → B) (T : Ctx A → A → Type) (T' : Ctx B → B → Type) [Syntax T] [Syntax T'] where
  R      {Γ : Ctx A} {τ : A} : T Γ τ → T' (Γ.map f) (f τ) → Prop
  var    {Γ : Ctx A} {τ : A} (x : Γ ∋ τ) : R (Syntax.var x) (Syntax.var (x.map f))
  rename {Γ Δ : Ctx A} {τ : A} {M : T Δ τ} {M'} {ρ : Ren Γ Δ} {ρ'} :
    R M M' → Ren.Sim f ρ ρ' → R (Syntax.rename M ρ) (Syntax.rename M' ρ')

namespace Sim

variable [Syntax T] [Syntax T'] (E : Sim f T T')

def Subst (σ : Subst T Γ Δ) (σ' : _root_.Subst T' (Γ.map f) (Δ.map f)) : Prop :=
  ∀ ⦃τ⦄ (x : Δ ∋ τ), E.R (σ x) (σ' (x.map f))

theorem id : E.Subst (Γ := Γ) Subst.id Subst.id := fun _ => E.var

theorem ext {σ σ'} (h : E.Subst (Γ := Γ) (Δ := Δ) σ σ') {N : T Γ τ} {N'} (hN : E.R N N') :
    E.Subst (σ.ext N) (σ'.ext N')
  | _, .here => hN
  | _, .there x => h x

theorem lift {σ σ'} (h : E.Subst (Γ := Γ) (Δ := Δ) σ σ') : E.Subst (σ.lift (τ := τ)) σ'.lift
  | _, .here => E.var .here
  | _, .there x => E.rename (h x) Ren.Sim.wk

end Sim
