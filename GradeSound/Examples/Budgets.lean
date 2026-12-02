-- §7.3: budgets
import GradeSound.Model.Lang
import GradeSound.Utils.Surface
import GradeSound.Utils.Show

open GPCF MPCF TPoMonoid TKA

namespace Budgets

inductive Base | compute | store | send | log

def Base.cost : Base → Nat
  | compute => 1 | store => 5 | send => 10 | log => 0

structure Op where
  base : Base
  n : Nat
  m : Nat
  h : base.cost + m ≤ n

instance : ToString Op where
  toString o := match o.base with | .compute => "compute" | .store => "store" | .send => "send" | .log => "log"

def Op.cost (o : Op) : Nat := o.base.cost

def cost (w : List Op) : Nat := (w.map Op.cost).sum

scoped instance : TKA Nat := (Typing.cost Op.cost).lang

abbrev Costs : Sig Op Nat where
  dom o := o.n
  cod o := o.m
  gr o  := .single o (by simpa [Typing.cost, Op.cost] using o.h)

abbrev compute (n m : Nat) (h : 1 + m ≤ n := by all_goals omega) : Op := ⟨.compute, n, m, h⟩
abbrev store   (n m : Nat) (h : 5 + m ≤ n := by all_goals omega) : Op := ⟨.store, n, m, h⟩
abbrev send    (n m : Nat) (h : 10 + m ≤ n := by all_goals omega) : Op := ⟨.send, n, m, h⟩
abbrev log     (n m : Nat) (h : 0 + m ≤ n := by all_goals omega) : Op := ⟨.log, n, m, h⟩

abbrev gr (o : Op) := Costs.gr o

---------------------------------------- Terms ----------------------------------------

@[grade_simp] def payG (f : Nat) := gr (compute (f + 16) (f + 15)) ∙ gr (store (f + 15) (f + 10)) ∙ gr (send (f + 10) f)
@[grade_simp] def notifyG (f : Nat) := gr (send (f + 10) f) + gr (compute (f + 10) f)
@[grade_simp] def loggerG (f : Nat) := (gr (log f f))⋆

def pay {f : Nat} : Costs ⨟ • ⊢ .mon (payG f) .nat := ⟪ op (compute _ _); op (store _ _); op (send _ _) ⟫

def notify {f : Nat} : Costs ⨟ • ⊢ .arr .nat (.mon (notifyG f) .nat) := ⟪
  λ x. ifz x then op (send _ _) else op (compute _ _) ⟫

def logger {f : Nat} : Costs ⨟ • ⊢ .mon (loggerG f) .nat := ⟪ fix r. op (log _ _); r ⟫

def spend (k : Nat) : Costs ⨟ • ⊢ .mon (payG 10 ∙ notifyG 0 ∙ loggerG 0) .nat := ⟪ pay; notify k; logger ⟫

---------------------------------------- Claims ----------------------------------------

theorem word_cost : (v : Word Costs.toOps n m) → cost v.toList + m ≤ n
  | .nil => by simp [Word.toList, cost]
  | .cons o v => by
    have := word_cost v; have := o.h
    simp only [Word.toList, cost, List.map_cons, List.sum_cons, Op.cost] at *; omega

variable {τ : GPCF.Ty Nat} {n m : Nat} {e : n ⇝ m} {w : List Op} {L : Op ⨟ • ⊢ .mon ⌊τ⌋}

theorem cost_le (M : Costs ⨟ • ⊢ .mon e τ) (h : (w, L) ∈ Tr (I^j ⌊M⌋)) : cost w ≤ n := by
  obtain ⟨_, -, -, ⟨v, rfl, -⟩, -⟩ := (grade_soundness M h).1
  exact Nat.le_trans (Nat.le_add_right _ _) (word_cost v)

theorem finished_cost_le (M : Costs ⨟ • ⊢ .mon e τ) (h : (w, L) ∈ Tr (I^j ⌊M⌋)) (hL : L.Value) :
    cost w + m ≤ n :=
  let ⟨v, hv, _⟩ := (grade_soundness M h).2 hL
  hv ▸ word_cost v

theorem spend_le {L : Op ⨟ • ⊢ .mon .nat} (h : (w, L) ∈ Tr (I^j ⌊spend k⌋)) : cost w ≤ 26 :=
  cost_le (spend k) h

end Budgets
