-- §3.1, Def. 3.1: the freer monad, its traces, and running it in a monad
import GradeSound.Algebra.Pomonoid

inductive Free (O : Type) (A : Type) : Type where
  | leaf : A → Free O A
  | node : O → Nat → (Nat → Free O A) → Free O A

inductive Tr : Free O A → List O → A → Prop where
  | leafTr : Tr (.leaf a) [] a
  | nodeTr : Tr (k m) w a → Tr (.node o n k) (o :: w) a

-- `(w, a) ∈ Tr t` stands for `Tr t w a`
instance : Membership (α × β) (α → β → Prop) := ⟨fun f p => f p.1 p.2⟩

namespace Free

def bind : Free O A → (A → Free O B) → Free O B
  | leaf a, k => k a
  | node o n c, k => node o n fun m => (c m).bind k

instance : Monad (Free O) where
  pure := leaf
  bind := bind

def init [Monad T] (run : O → Nat → T Nat) : Free O A → T A
  | leaf a => pure a
  | node o n k => run o n >>= fun m => (k m).init run

end Free

theorem Free.exists_trace : (t : Free O A) → ∃ w a, Tr t w a
  | .leaf a => ⟨[], a, .leafTr⟩
  | .node _ _ k => let ⟨_, a, h⟩ := exists_trace (k 0); ⟨_, a, .nodeTr h⟩

inductive Free.All (p : O → Prop) (q : A → Prop) : Free O A → Prop where
  | leaf : q a → All p q (.leaf a)
  | node : p o → (∀ m, All p q (k m)) → All p q (.node o n k)

theorem Free.All.bind {p : O → Prop} {q : A → Prop} {r : B → Prop} {f : A → Free O B} :
    {t : Free O A} → All p q t → (∀ a, q a → All p r (f a)) → All p r (t >>= f)
  | .leaf _, .leaf h, hf => hf _ h
  | .node .., .node h hk, hf => .node h fun m => (hk m).bind hf

theorem Free.All.trace {p : O → Prop} {q : A → Prop} : {t : Free O A} → All p q t → Tr t w a → (∀ o ∈ w, p o) ∧ q a
  | _, .leaf h, .leafTr => ⟨nofun, h⟩
  | _, .node h hk, .nodeTr ht =>
    let ⟨hw, ha⟩ := (hk _).trace ht
    ⟨fun _ ho => (List.mem_cons.mp ho).elim (· ▸ h) (hw _), ha⟩
