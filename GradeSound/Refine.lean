-- App. D: running in other monads (Def. D.1, Lemma D.2, Thm. D.3)
import GradeSound.Recipe

open TPoMonoid

variable {𝔼 : Type} [TPoMonoid 𝔼] {O : Type} {S : Sig O 𝔼} {P : GrType 𝔼} {κ₁ κ₂ : 𝔼}

class OpMonad (S : Sig O 𝔼) (𝕋 : GrType 𝔼 → GrType 𝔼) [∀ P, Graded (𝕋 P)] extends FlexMonad 𝕋 where
  op {P : GrType 𝔼} {κ : 𝔼} (o : O) {e : S.cod o ⇝ κ} : Nat → (Nat → 𝕋 P e) → 𝕋 P (S.gr o ∙ e)

def FreeE.init {𝕋 : GrType 𝔼 → GrType 𝔼} [∀ P, Graded (𝕋 P)] [OpMonad S 𝕋] {κ₁ κ₂ : 𝔼} {e : κ₁ ⇝ κ₂} :
    FreeE S P e → 𝕋 P e
  | leaf p     => FlexMonad.pure p
  | node o n k => OpMonad.op o n fun m => (k m).init
  | coerce h t => Graded.coerce h t.init

structure Refines (S : Sig O 𝔼) (𝕋 : GrType 𝔼 → GrType 𝔼) [∀ P, Graded (𝕋 P)] [OpMonad S 𝕋] (T : Type → Type) [Monad T]
    (run : O → Nat → T Nat) where
  U {P : GrType 𝔼} {A : Type} {κ₂ : 𝔼} (f : ∀ {κ} {e : κ ⇝ κ₂}, P e → A) {κ₁ : 𝔼} {e : κ₁ ⇝ κ₂} : 𝕋 P e → T A
  U_pure {P : GrType 𝔼} {A : Type} {κ₂ : 𝔼} (f : ∀ {κ} {e : κ ⇝ κ₂}, P e → A) {κ₁ : 𝔼} {e : κ₁ ⇝ κ₂}
    (p : P e) : U f (FlexMonad.pure p) = pure (f p)
  U_coerce {P : GrType 𝔼} {A : Type} {κ₂ : 𝔼} (f : ∀ {κ} {e : κ ⇝ κ₂}, P e → A) {κ₁ : 𝔼} {e₁ e₂ : κ₁ ⇝ κ₂}
    (h : e₁ ≤ e₂) (t : 𝕋 P e₁) : U f (Graded.coerce h t) = U f t
  U_op {P : GrType 𝔼} {A : Type} {κ₂ : 𝔼} (f : ∀ {κ} {e : κ ⇝ κ₂}, P e → A) (o : O) {e : S.cod o ⇝ κ₂}
    (n : Nat) (k : Nat → 𝕋 P e) : U f (OpMonad.op o n k) = run o n >>= fun m => U f (k m)

variable {𝕋 : GrType 𝔼 → GrType 𝔼} [∀ P, Graded (𝕋 P)] [OpMonad S 𝕋] {T : Type → Type} [Monad T] {run : O → Nat → T Nat}

theorem Refines.init_erase (R : Refines S 𝕋 T run) {A : Type} (f : ∀ {κ} {e : κ ⇝ κ₂}, P e → A) {e : κ₁ ⇝ κ₂}
    (t : FreeE S P e) : (t.erase f).init run = R.U f t.init := by
  induction t with
  | leaf p => exact (R.U_pure f p).symm
  | node o n k ih => exact (congrArg _ (funext fun m => ih m f)).trans (R.U_op f o n _).symm
  | coerce h t ih => exact (ih f).trans (R.U_coerce f h _).symm

theorem Refines.transfer (R : Refines S 𝕋 T run) {G : GradeStep S P} {U : Step O Q} (E : Erasure G U)
    {e : κ₁ ⇝ κ₂} (N : P e) (n : Nat) : (U.run n (E.erase N)).init run = R.U E.erase (G.run n N).init := by
  rw [← E.erase_run]
  exact R.init_erase _ _

instance : OpMonad S (FreeE S) where
  op := .node

def FreeE.refines : Refines S (FreeE S) (Free O) (fun o n => .node o n .leaf) where
  U f      := FreeE.erase f
  U_pure   := by intros; rfl
  U_coerce := by intros; rfl
  U_op     := by intros; rfl

theorem Free.init_node (t : Free O A) : t.init (fun o n => .node o n .leaf) = t := by
  induction t with
  | leaf a => rfl
  | node o n k ih => exact congrArg (Free.node o n) (funext ih)

theorem FreeE.init_self {e : κ₁ ⇝ κ₂} (t : FreeE S P e) : t.init (𝕋 := FreeE S) = t := by
  induction t with
  | leaf p => rfl
  | node o n k ih => exact congrArg (FreeE.node o n) (funext ih)
  | coerce h t ih => exact congrArg (FreeE.coerce h) ih

theorem FreeE.refines_transfer {G : GradeStep S P} {U : Step O Q} (E : Erasure G U) {e : κ₁ ⇝ κ₂} (N : P e)
    (n : Nat) : U.run n (E.erase N) = (G.run n N).erase E.erase := by
  simpa [Free.init_node, FreeE.init_self, FreeE.refines] using FreeE.refines.transfer E N n
